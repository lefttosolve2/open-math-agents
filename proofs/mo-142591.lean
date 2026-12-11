import OMAStatements.S_mo_142591

/-!
# Disproof of MathOverflow 142591: Different and discriminant for finite invariants

We refute the equality `N_{B/A}(δ_{B/A}) = D_{B/A}` using the two-dimensional normal
Cohen-Macaulay non-Gorenstein cone over the twisted cubic:
`B = ℂ[s³, s²t, st², t³] ⊂ ℂ[s, t]` with the cyclic group `G = ℤ/3ℤ` acting by
`(s, t) ↦ (s, ζt)` where `ζ = (-1 + i√3)/2` is a primitive cube root of unity.
The invariant subalgebra is the smooth polynomial ring `A = B^G = ℂ[u, v]` (`u = s³`, `v = t³`),
`B` is free of rank 3 over `A` with basis `{1, s²t, st²}`, and `Spec B → Spec A` is standard étale
away from `V(uv)`. However, `u²v² ∈ D_{B/A}` while every element `b ∈ δ_{B/A}` satisfies
`N_{B/A}(b) ∈ ⟨u³v², u²v³⟩`, so `u²v² ∉ N_{B/A}(δ_{B/A})`.
-/

namespace Counterexample142591

open MvPolynomial OMA.S_mo_142591
open scoped Pointwise

/-! ### Step 1: Primitive cube root of unity in `ℂ` -/

noncomputable def zeta : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma zeta_sq : zeta ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · simp only [zeta, sq, Complex.mul_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [zeta, sq, Complex.mul_im]
    ring

lemma zeta_cube : zeta ^ 3 = 1 := by
  rw [pow_succ, zeta_sq]
  apply Complex.ext
  · simp only [zeta, Complex.mul_re, Complex.one_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [zeta, Complex.mul_im, Complex.one_im]
    ring

lemma zeta_ne_one : zeta ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num [zeta] at this

lemma zeta_sq_ne_one : zeta ^ 2 ≠ 1 := by
  intro h
  rw [zeta_sq] at h
  have := congrArg Complex.re h
  norm_num at this

lemma zeta_pow_mod (n : ℕ) : zeta ^ n = zeta ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, zeta_cube, one_pow, one_mul]

lemma zeta_pow_eq_one_iff (n : ℕ) : zeta ^ n = 1 ↔ n % 3 = 0 := by
  rw [zeta_pow_mod]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 3
  · simp
  · exact ⟨fun h1 => absurd (by simpa using h1) zeta_ne_one, by omega⟩
  · exact ⟨fun h1 => absurd h1 zeta_sq_ne_one, by omega⟩

/-! ### Step 2: Ambient polynomial ring and scaling automorphisms -/

abbrev P : Type := MvPolynomial (Fin 2) ℂ
noncomputable abbrev X0 : P := MvPolynomial.X 0
noncomputable abbrev X1 : P := MvPolynomial.X 1
noncomputable abbrev CP (c : ℂ) : P := MvPolynomial.C c

noncomputable def scaleHom (a : Fin 2 → ℂ) : P →ₐ[ℂ] P :=
  MvPolynomial.aeval (fun i => CP (a i) * MvPolynomial.X i)

lemma monomial_fin2_eq (m : Fin 2 →₀ ℕ) (c : ℂ) :
    monomial m c = CP c * (X0 ^ m 0 * X1 ^ m 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]

lemma scaleHom_monomial (a : Fin 2 → ℂ) (m : Fin 2 →₀ ℕ) (c : ℂ) :
    scaleHom a (monomial m c) = monomial m (c * a 0 ^ m 0 * a 1 ^ m 1) := by
  rw [monomial_fin2_eq, monomial_fin2_eq]
  simp only [scaleHom, CP, X0, X1, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq]
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
  ring

lemma coeff_scaleHom (a : Fin 2 → ℂ) (m : Fin 2 →₀ ℕ) (p : P) :
    coeff m (scaleHom a p) = a 0 ^ m 0 * a 1 ^ m 1 * coeff m p := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [scaleHom_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq]
    ring

lemma scaleHom_comp (a b : Fin 2 → ℂ) :
    (scaleHom a).comp (scaleHom b) = scaleHom (fun i => a i * b i) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, scaleHom, CP, map_mul, aeval_C, aeval_X, algebraMap_eq]
  ring

lemma scaleHom_one : scaleHom (fun _ => 1) = AlgHom.id ℂ P := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [scaleHom, CP]

noncomputable def sigmaHom : P →ₐ[ℂ] P := scaleHom ![zeta, zeta]
noncomputable def sigmaInvHom : P →ₐ[ℂ] P := scaleHom ![zeta ^ 2, zeta ^ 2]

lemma sigmaHom_X0 : sigmaHom X0 = CP zeta * X0 := by
  simp [sigmaHom, scaleHom, X0, CP]

lemma sigmaHom_X1 : sigmaHom X1 = CP zeta * X1 := by
  simp [sigmaHom, scaleHom, X1, CP]

noncomputable def sigmaEquiv : P ≃ₐ[ℂ] P :=
  AlgEquiv.ofAlgHom sigmaHom sigmaInvHom
    (by
      rw [sigmaHom, sigmaInvHom, scaleHom_comp, ← scaleHom_one]
      refine congrArg scaleHom ?_
      funext i
      fin_cases i
      · change zeta * zeta ^ 2 = 1
        rw [← pow_succ', zeta_cube]
      · change zeta * zeta ^ 2 = 1
        rw [← pow_succ', zeta_cube])
    (by
      rw [sigmaInvHom, sigmaHom, scaleHom_comp, ← scaleHom_one]
      refine congrArg scaleHom ?_
      funext i
      fin_cases i
      · change zeta ^ 2 * zeta = 1
        rw [← pow_succ, zeta_cube]
      · change zeta ^ 2 * zeta = 1
        rw [← pow_succ, zeta_cube])

lemma coeff_sigmaHom (m : Fin 2 →₀ ℕ) (p : P) :
    coeff m (sigmaHom p) = zeta ^ (m 0 + m 1) * coeff m p := by
  rw [sigmaHom, coeff_scaleHom]
  simp [pow_add]

/-! ### Step 3: The cone over the twisted cubic `B` -/

noncomputable def BSubalg : Subalgebra ℂ P where
  carrier := {p : P | sigmaHom p = p}
  mul_mem' ha hb := by change sigmaHom (_ * _) = _; rw [map_mul, ha, hb]
  add_mem' ha hb := by change sigmaHom (_ + _) = _; rw [map_add, ha, hb]
  algebraMap_mem' c := by change sigmaHom _ = _; exact AlgHom.commutes sigmaHom c

structure B : Type where
  val : P
  mem : val ∈ BSubalg

lemma B.fix (b : B) : sigmaHom b.val = b.val := b.mem
lemma B.ext {x y : B} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl
lemma B.val_injective : Function.Injective B.val := fun _ _ h => B.ext h

noncomputable instance : Zero B := ⟨⟨0, BSubalg.zero_mem⟩⟩
noncomputable instance : One B := ⟨⟨1, BSubalg.one_mem⟩⟩
noncomputable instance : Add B := ⟨fun x y => ⟨x.val + y.val, BSubalg.add_mem x.mem y.mem⟩⟩
noncomputable instance : Neg B := ⟨fun x => ⟨-x.val, BSubalg.neg_mem x.mem⟩⟩
noncomputable instance : Sub B := ⟨fun x y => ⟨x.val - y.val, BSubalg.sub_mem x.mem y.mem⟩⟩
noncomputable instance : Mul B := ⟨fun x y => ⟨x.val * y.val, BSubalg.mul_mem x.mem y.mem⟩⟩
noncomputable instance : SMul ℕ B := ⟨fun n x => ⟨n • x.val, nsmul_mem x.mem n⟩⟩
noncomputable instance : SMul ℤ B := ⟨fun n x => ⟨n • x.val, zsmul_mem x.mem n⟩⟩
noncomputable instance : Pow B ℕ := ⟨fun x n => ⟨x.val ^ n, BSubalg.pow_mem x.mem n⟩⟩
noncomputable instance : NatCast B := ⟨fun n => ⟨n, natCast_mem BSubalg n⟩⟩
noncomputable instance : IntCast B := ⟨fun n => ⟨n, intCast_mem BSubalg n⟩⟩

noncomputable instance : CommRing B :=
  B.val_injective.commRing B.val rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

noncomputable def BValRingHom : B →+* P where
  toFun := B.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance : IsDomain B := B.val_injective.isDomain BValRingHom

noncomputable instance : SMul ℂ B :=
  ⟨fun c x => ⟨c • x.val, BSubalg.smul_mem x.mem c⟩⟩

noncomputable instance : Algebra ℂ B where
  algebraMap :=
    { toFun := fun c => ⟨algebraMap ℂ P c, BSubalg.algebraMap_mem c⟩
      map_one' := B.ext (map_one _)
      map_mul' x y := B.ext (map_mul _ x y)
      map_zero' := B.ext (map_zero _)
      map_add' x y := B.ext (map_add _ x y) }
  commutes' r x := B.ext (Algebra.commutes r x.val)
  smul_def' r x := B.ext (Algebra.smul_def r x.val)

@[simp] lemma B.val_mk (p : P) (hp : p ∈ BSubalg) : (B.mk p hp).val = p := rfl
@[simp] lemma B.val_zero : (0 : B).val = 0 := rfl
@[simp] lemma B.val_one : (1 : B).val = 1 := rfl
@[simp] lemma B.val_add (x y : B) : (x + y).val = x.val + y.val := rfl
@[simp] lemma B.val_mul (x y : B) : (x * y).val = x.val * y.val := rfl
@[simp] lemma B.val_smul (c : ℂ) (x : B) : (c • x).val = c • x.val := rfl

noncomputable def BValHom : B →ₐ[ℂ] P where
  toRingHom := BValRingHom
  commutes' _ := rfl

lemma BValHom_apply (b : B) : BValHom b = b.val := rfl
lemma BValHom_injective : Function.Injective BValHom := B.val_injective

lemma mem_BSubalg_iff_coeff (p : P) :
    p ∈ BSubalg ↔ ∀ m : Fin 2 →₀ ℕ, coeff m p ≠ 0 → (m 0 + m 1) % 3 = 0 := by
  change sigmaHom p = p ↔ _
  rw [MvPolynomial.ext_iff]
  constructor
  · intro h m hm
    have h1 := h m
    rw [coeff_sigmaHom] at h1
    have h2 : (zeta ^ (m 0 + m 1) - 1) * coeff m p = 0 := by linear_combination h1
    have h3 : zeta ^ (m 0 + m 1) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hm)
    exact (zeta_pow_eq_one_iff _).mp h3
  · intro h m
    rw [coeff_sigmaHom]
    by_cases hm : coeff m p = 0
    · simp [hm]
    · rw [(zeta_pow_eq_one_iff _).mpr (h m hm), one_mul]

lemma monomial_mem_BSubalg (m : Fin 2 →₀ ℕ) (c : ℂ) (hm : (m 0 + m 1) % 3 = 0) :
    monomial m c ∈ BSubalg := by
  rw [mem_BSubalg_iff_coeff]
  intro n hn
  rw [coeff_monomial] at hn
  split_ifs at hn with h
  · subst h; exact hm
  · exact absurd rfl hn

noncomputable def uB : B :=
  B.mk (X0 ^ 3) (by
    change sigmaHom (X0 ^ 3) = X0 ^ 3
    rw [map_pow, sigmaHom_X0, mul_pow, ← map_pow, zeta_cube, map_one, one_mul])

noncomputable def e1B : B :=
  B.mk (X0 ^ 2 * X1) (by
    change sigmaHom (X0 ^ 2 * X1) = X0 ^ 2 * X1
    rw [map_mul, map_pow, sigmaHom_X0, sigmaHom_X1]
    have h : CP zeta ^ 2 * CP zeta = (1 : P) := by
      rw [← map_pow, ← map_mul, ← pow_succ, zeta_cube, map_one]
    calc (CP zeta * X0) ^ 2 * (CP zeta * X1)
        = (CP zeta ^ 2 * CP zeta) * (X0 ^ 2 * X1) := by ring
      _ = X0 ^ 2 * X1 := by rw [h, one_mul])

noncomputable def e2B : B :=
  B.mk (X0 * X1 ^ 2) (by
    change sigmaHom (X0 * X1 ^ 2) = X0 * X1 ^ 2
    rw [map_mul, map_pow, sigmaHom_X0, sigmaHom_X1]
    have h : CP zeta * CP zeta ^ 2 = (1 : P) := by
      rw [← map_pow, ← map_mul, ← pow_succ', zeta_cube, map_one]
    calc (CP zeta * X0) * (CP zeta * X1) ^ 2
        = (CP zeta * CP zeta ^ 2) * (X0 * X1 ^ 2) := by ring
      _ = X0 * X1 ^ 2 := by rw [h, one_mul])

noncomputable def vB : B :=
  B.mk (X1 ^ 3) (by
    change sigmaHom (X1 ^ 3) = X1 ^ 3
    rw [map_pow, sigmaHom_X1, mul_pow, ← map_pow, zeta_cube, map_one, one_mul])

lemma monomial_mem_adjoin_B (k : ℕ) :
    ∀ (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 3 * k),
      B.mk (monomial m (1 : ℂ)) (monomial_mem_BSubalg m 1 (by omega)) ∈
        Algebra.adjoin ℂ ({uB, e1B, e2B, vB} : Set B) := by
  induction k with
  | zero =>
    intro m hm
    have h0 : m = 0 := by
      ext i; fin_cases i <;> simp <;> omega
    subst h0
    have : B.mk (monomial 0 (1 : ℂ)) (monomial_mem_BSubalg 0 1 (by omega)) = 1 := by
      apply B.ext; simp [monomial_zero']
    rw [this]
    exact Subalgebra.one_mem _
  | succ k ih =>
    intro m hm
    by_cases h30 : 3 ≤ m 0
    · let m' : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0 - 3) + Finsupp.single 1 (m 1)
      have hm' : m' 0 + m' 1 = 3 * k := by simp [m']; omega
      have hmul : B.mk (monomial m (1 : ℂ)) (monomial_mem_BSubalg m 1 (by omega)) =
          B.mk (monomial m' (1 : ℂ)) (monomial_mem_BSubalg m' 1 (by omega)) * uB := by
        apply B.ext
        simp only [B.val_mul, uB, monomial_fin2_eq, map_one, one_mul, m',
          Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h30]
      rw [hmul]
      exact Subalgebra.mul_mem _ (ih m' hm') (Algebra.subset_adjoin (by simp))
    · by_cases h20 : m 0 = 2
      · have h11 : 1 ≤ m 1 := by omega
        let m' : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 (m 1 - 1)
        have hm' : m' 0 + m' 1 = 3 * k := by simp [m']; omega
        have hmul : B.mk (monomial m (1 : ℂ)) (monomial_mem_BSubalg m 1 (by omega)) =
            B.mk (monomial m' (1 : ℂ)) (monomial_mem_BSubalg m' 1 (by omega)) * e1B := by
          apply B.ext
          simp only [B.val_mul, e1B, monomial_fin2_eq, map_one, one_mul, m',
            Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, pow_zero,
            h20]
          rw [mul_left_comm, ← pow_succ, Nat.sub_add_cancel h11]
        rw [hmul]
        exact Subalgebra.mul_mem _ (ih m' hm') (Algebra.subset_adjoin (by simp))
      · by_cases h10 : m 0 = 1
        · have h12 : 2 ≤ m 1 := by omega
          let m' : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 (m 1 - 2)
          have hm' : m' 0 + m' 1 = 3 * k := by simp [m']; omega
          have hmul : B.mk (monomial m (1 : ℂ)) (monomial_mem_BSubalg m 1 (by omega)) =
              B.mk (monomial m' (1 : ℂ)) (monomial_mem_BSubalg m' 1 (by omega)) * e2B := by
            apply B.ext
            simp only [B.val_mul, e2B, monomial_fin2_eq, map_one, one_mul, m',
              Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, pow_zero,
              h10, pow_one]
            rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel h12]
          rw [hmul]
          exact Subalgebra.mul_mem _ (ih m' hm') (Algebra.subset_adjoin (by simp))
        · have h00 : m 0 = 0 := by omega
          have h13 : 3 ≤ m 1 := by omega
          let m' : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 (m 1 - 3)
          have hm' : m' 0 + m' 1 = 3 * k := by simp [m']; omega
          have hmul : B.mk (monomial m (1 : ℂ)) (monomial_mem_BSubalg m 1 (by omega)) =
              B.mk (monomial m' (1 : ℂ)) (monomial_mem_BSubalg m' 1 (by omega)) * vB := by
            apply B.ext
            simp only [B.val_mul, vB, monomial_fin2_eq, map_one, one_mul, m',
              Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, pow_zero,
              h00]
            rw [← pow_add, Nat.sub_add_cancel h13]
          rw [hmul]
          exact Subalgebra.mul_mem _ (ih m' hm') (Algebra.subset_adjoin (by simp))

instance instFiniteTypeB : Algebra.FiniteType ℂ B := by
  classical
  refine ⟨⟨{uB, e1B, e2B, vB}, ?_⟩⟩
  rw [eq_top_iff]
  intro b _
  have hsum : b = ∑ m ∈ b.val.support.attach,
      (coeff m.1 b.val) •
        B.mk (monomial m.1 (1 : ℂ))
          (monomial_mem_BSubalg m.1 1
            ((mem_BSubalg_iff_coeff b.val).mp b.mem m.1 (mem_support_iff.mp m.2))) := by
    apply B.ext
    change BValHom b = BValHom (∑ m ∈ b.val.support.attach, _)
    rw [map_sum]
    simp only [BValHom_apply, B.val_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach b.val.support (fun m => monomial m (coeff m b.val))]
    exact b.val.as_sum
  rw [hsum]
  refine Subalgebra.sum_mem _ fun m _ => ?_
  refine Subalgebra.smul_mem _ ?_ _
  have hmod : (m.1 0 + m.1 1) % 3 = 0 :=
    (mem_BSubalg_iff_coeff b.val).mp b.mem m.1 (mem_support_iff.mp m.2)
  simpa [Finset.coe_insert, Finset.coe_singleton] using
    monomial_mem_adjoin_B ((m.1 0 + m.1 1) / 3) m.1 (by omega)

/-! ### Step 4: `B` is integrally closed (normal) -/

instance instIsIntegrallyClosedB : IsIntegrallyClosed B := by
  rw [isIntegrallyClosed_iff (FractionRing B)]
  intro x hx
  have hg_inj : Function.Injective ((algebraMap P (FractionRing P)).comp BValHom.toRingHom) :=
    (IsFractionRing.injective P (FractionRing P)).comp BValHom_injective
  obtain ⟨ι, hι⟩ : ∃ ι : FractionRing B →+* FractionRing P,
      ι.comp (algebraMap B (FractionRing B)) =
        (algebraMap P (FractionRing P)).comp BValHom.toRingHom :=
    ⟨IsFractionRing.lift hg_inj, IsLocalization.lift_comp _⟩
  have hσ_inj : Function.Injective ((algebraMap P (FractionRing P)).comp sigmaHom.toRingHom) :=
    (IsFractionRing.injective P (FractionRing P)).comp sigmaEquiv.injective
  obtain ⟨σK, hσK⟩ : ∃ σK : FractionRing P →+* FractionRing P,
      σK.comp (algebraMap P (FractionRing P)) =
        (algebraMap P (FractionRing P)).comp sigmaHom.toRingHom :=
    ⟨IsFractionRing.lift hσ_inj, IsLocalization.lift_comp _⟩
  have hIx : IsIntegral P (ι x) := by
    rcases hx with ⟨f, hf_monic, hf_eval⟩
    refine ⟨f.map BValHom.toRingHom, hf_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← hι, ← Polynomial.hom_eval₂, hf_eval, map_zero]
  have hP_ic : IsIntegrallyClosed P := UniqueFactorizationMonoid.instIsIntegrallyClosed
  obtain ⟨p, hp⟩ := (isIntegrallyClosed_iff (FractionRing P)).mp hP_ic hIx
  have hι_app : ∀ b : B,
      ι (algebraMap B (FractionRing B) b) = algebraMap P (FractionRing P) b.val :=
    fun b => RingHom.congr_fun hι b
  have hσK_app : ∀ q : P,
      σK (algebraMap P (FractionRing P) q) = algebraMap P (FractionRing P) (sigmaHom q) :=
    fun q => RingHom.congr_fun hσK q
  have hσx : σK (ι x) = ι x := by
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    simp only [map_div₀]
    rw [hι_app n, hι_app d, hσK_app n.val, hσK_app d.val, n.fix, d.fix]
  have hp_fix : sigmaHom p = p := by
    apply IsFractionRing.injective P (FractionRing P)
    calc algebraMap P (FractionRing P) (sigmaHom p)
        = σK (algebraMap P (FractionRing P) p) := (hσK_app p).symm
      _ = σK (ι x) := by rw [hp]
      _ = ι x := hσx
      _ = algebraMap P (FractionRing P) p := hp.symm
  have hp_mem : p ∈ BSubalg := hp_fix
  refine ⟨B.mk p hp_mem, ?_⟩
  apply ι.injective
  rw [hι_app]
  exact hp

/-! ### Step 5: Group `G = Multiplicative (ZMod 3)` acting on `B` -/

abbrev G : Type := Multiplicative (ZMod 3)

noncomputable def tauHom (g : G) : P →ₐ[ℂ] P :=
  scaleHom ![1, zeta ^ (Multiplicative.toAdd g).val]

lemma tauHom_one : tauHom 1 = AlgHom.id ℂ P := by
  rw [tauHom, ← scaleHom_one]
  refine congrArg scaleHom ?_
  funext i
  fin_cases i
  · rfl
  · change zeta ^ (0 : ZMod 3).val = 1
    simp

lemma tauHom_mul (g h : G) : tauHom (g * h) = (tauHom g).comp (tauHom h) := by
  rw [tauHom, tauHom, tauHom, scaleHom_comp]
  refine congrArg scaleHom ?_
  funext i
  fin_cases i
  · change (1 : ℂ) = 1 * 1; ring
  · change zeta ^ ((Multiplicative.toAdd g + Multiplicative.toAdd h : ZMod 3).val) =
      zeta ^ (Multiplicative.toAdd g).val * zeta ^ (Multiplicative.toAdd h).val
    rw [ZMod.val_add, ← pow_add,
      zeta_pow_mod ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val)]

lemma sigmaHom_tauHom (g : G) (p : P) : sigmaHom (tauHom g p) = tauHom g (sigmaHom p) := by
  have h : sigmaHom.comp (tauHom g) = (tauHom g).comp sigmaHom := by
    rw [sigmaHom, tauHom, scaleHom_comp, scaleHom_comp]
    refine congrArg scaleHom ?_
    funext i
    fin_cases i
    · change zeta * 1 = 1 * zeta; ring
    · change zeta * zeta ^ (Multiplicative.toAdd g).val =
        zeta ^ (Multiplicative.toAdd g).val * zeta; ring
  exact AlgHom.congr_fun h p

noncomputable instance instMulSemiringActionGB : MulSemiringAction G B where
  smul g b := B.mk (tauHom g b.val) (by
    change sigmaHom (tauHom g b.val) = tauHom g b.val
    rw [sigmaHom_tauHom, b.fix])
  one_smul b := by
    apply B.ext
    change tauHom 1 b.val = b.val
    rw [tauHom_one, AlgHom.id_apply]
  mul_smul g h b := by
    apply B.ext
    change tauHom (g * h) b.val = tauHom g (tauHom h b.val)
    rw [tauHom_mul, AlgHom.comp_apply]
  smul_zero g := B.ext (map_zero (tauHom g))
  smul_add g b c := B.ext (map_add (tauHom g) b.val c.val)
  smul_one g := B.ext (map_one (tauHom g))
  smul_mul g b c := B.ext (map_mul (tauHom g) b.val c.val)

instance instSMulCommClassGCB : SMulCommClass G ℂ B where
  smul_comm g c b := by
    apply B.ext
    exact map_smul (tauHom g) c b.val

lemma card_G_ne_zero : (Nat.card G : ℂ) ≠ 0 := by
  have h : Nat.card G = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [h]
  norm_num

/-! ### Step 6: Invariant subalgebra `A = B^G` and isomorphism `P ≃ₐ[ℂ] A` -/

abbrev A : Type := ↥(invSubalgebra ℂ G B)

lemma coeff_tauHom (g : G) (m : Fin 2 →₀ ℕ) (p : P) :
    coeff m (tauHom g p) = zeta ^ ((Multiplicative.toAdd g).val * m 1) * coeff m p := by
  rw [tauHom, coeff_scaleHom]
  simp [pow_mul]

lemma mem_A_iff_coeff (b : B) :
    b ∈ invSubalgebra ℂ G B ↔ ∀ m : Fin 2 →₀ ℕ, coeff m b.val ≠ 0 → m 1 % 3 = 0 := by
  constructor
  · intro h m hm
    let g1 : G := Multiplicative.ofAdd (1 : ZMod 3)
    have h1 := congrArg (fun z : B => coeff m z.val) (h g1)
    change coeff m (tauHom g1 b.val) = coeff m b.val at h1
    rw [coeff_tauHom] at h1
    have hval : (Multiplicative.toAdd g1).val = 1 := rfl
    rw [hval, one_mul] at h1
    have h2 : (zeta ^ m 1 - 1) * coeff m b.val = 0 := by linear_combination h1
    have h3 : zeta ^ m 1 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hm)
    exact (zeta_pow_eq_one_iff _).mp h3
  · intro h g
    apply B.ext
    change tauHom g b.val = b.val
    ext m
    rw [coeff_tauHom]
    by_cases hm : coeff m b.val = 0
    · simp [hm]
    · have hmod := h m hm
      have hdiv : ((Multiplicative.toAdd g).val * m 1) % 3 = 0 := by
        rw [Nat.mul_mod, hmod, mul_zero, Nat.zero_mod]
      rw [(zeta_pow_eq_one_iff _).mpr hdiv, one_mul]

lemma mem_A_coeff_both (a : A) (m : Fin 2 →₀ ℕ) (hm : coeff m a.1.val ≠ 0) :
    m 0 % 3 = 0 ∧ m 1 % 3 = 0 := by
  have h1 := (mem_A_iff_coeff a.1).mp a.2 m hm
  have h2 := (mem_BSubalg_iff_coeff a.1.val).mp a.1.mem m hm
  exact ⟨by omega, h1⟩

noncomputable def uA : A :=
  ⟨uB, (mem_A_iff_coeff uB).mpr fun m hm => by
    have : uB.val = monomial (Finsupp.single 0 3) (1 : ℂ) := by
      simp [uB, monomial_fin2_eq]
    rw [this, coeff_monomial] at hm
    split_ifs at hm with h
    · subst h; simp
    · exact absurd rfl hm⟩

noncomputable def vA : A :=
  ⟨vB, (mem_A_iff_coeff vB).mpr fun m hm => by
    have : vB.val = monomial (Finsupp.single 1 3) (1 : ℂ) := by
      simp [vB, monomial_fin2_eq]
    rw [this, coeff_monomial] at hm
    split_ifs at hm with h
    · subst h; simp
    · exact absurd rfl hm⟩

noncomputable def eATo : P →ₐ[ℂ] A := MvPolynomial.aeval ![uA, vA]

lemma eATo_monomial_val (n : Fin 2 →₀ ℕ) (c : ℂ) :
    (eATo (monomial n c)).1.val = monomial (3 • n) c := by
  rw [monomial_fin2_eq, monomial_fin2_eq]
  have hval : (eATo (CP c * (X0 ^ n 0 * X1 ^ n 1))).1.val =
      BValHom ((invSubalgebra ℂ G B).val (eATo (CP c * (X0 ^ n 0 * X1 ^ n 1)))) := rfl
  rw [hval]
  have hu : BValHom ((invSubalgebra ℂ G B).val uA) = X0 ^ 3 := rfl
  have hv : BValHom ((invSubalgebra ℂ G B).val vA) = X1 ^ 3 := rfl
  simp only [eATo, CP, X0, X1, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, AlgHom.commutes, hu, hv, algebraMap_eq, Finsupp.smul_apply, smul_eq_mul]
  rw [← pow_mul, ← pow_mul]

lemma coeff_eATo_smul (n : Fin 2 →₀ ℕ) (p : P) :
    coeff (3 • n) (eATo p).1.val = coeff n p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [eATo_monomial_val, coeff_monomial, coeff_monomial]
    have hiff : 3 • m = 3 • n ↔ m = n := by
      constructor
      · intro h
        ext i
        have := congrArg (fun f : Fin 2 →₀ ℕ => f i) h
        simp only [Finsupp.smul_apply, smul_eq_mul] at this
        omega
      · intro h; rw [h]
    simp [hiff]
  | add p q hp hq =>
    rw [map_add, Subalgebra.coe_add, B.val_add, coeff_add, coeff_add, hp, hq]

lemma eATo_bijective : Function.Bijective eATo := by
  constructor
  · intro p q hpq
    ext n
    rw [← coeff_eATo_smul n p, ← coeff_eATo_smul n q, hpq]
  · intro a
    let p : P := ∑ m ∈ a.1.val.support,
      monomial (Finsupp.single 0 (m 0 / 3) + Finsupp.single 1 (m 1 / 3)) (coeff m a.1.val)
    refine ⟨p, ?_⟩
    apply Subtype.ext
    apply B.ext
    change BValHom ((invSubalgebra ℂ G B).val (eATo p)) = a.1.val
    rw [map_sum, map_sum, map_sum]
    conv_rhs => rw [a.1.val.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    change (eATo _).1.val = _
    rw [eATo_monomial_val]
    have ⟨h0, h1⟩ := mem_A_coeff_both a m (mem_support_iff.mp hm)
    have hm_eq : 3 • (Finsupp.single 0 (m 0 / 3) + Finsupp.single 1 (m 1 / 3)) = m := by
      apply Finsupp.ext
      intro i
      fin_cases i
      · simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
        change 3 * (m 0 / 3 + 0) = m 0
        omega
      · simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
        change 3 * (0 + m 1 / 3) = m 1
        omega
    rw [hm_eq]

noncomputable def eA : P ≃ₐ[ℂ] A := AlgEquiv.ofBijective eATo eATo_bijective

lemma eA_X0 : eA X0 = uA := by simp [eA, eATo, X0]
lemma eA_X1 : eA X1 = vA := by simp [eA, eATo, X1]

instance instIsIntegrallyClosedA : IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hg_inj : Function.Injective ((algebraMap P (FractionRing P)).comp eA.symm.toRingHom) :=
    (IsFractionRing.injective P (FractionRing P)).comp eA.symm.injective
  obtain ⟨ι, hι⟩ : ∃ ι : FractionRing A →+* FractionRing P,
      ι.comp (algebraMap A (FractionRing A)) =
        (algebraMap P (FractionRing P)).comp eA.symm.toRingHom :=
    ⟨IsFractionRing.lift hg_inj, IsLocalization.lift_comp _⟩
  have hIx : IsIntegral P (ι x) := by
    rcases hx with ⟨f, hf_monic, hf_eval⟩
    refine ⟨f.map eA.symm.toRingHom, hf_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← hι, ← Polynomial.hom_eval₂, hf_eval, map_zero]
  have hP_ic : IsIntegrallyClosed P := UniqueFactorizationMonoid.instIsIntegrallyClosed
  obtain ⟨p, hp⟩ := (isIntegrallyClosed_iff (FractionRing P)).mp hP_ic hIx
  have hι_app : ∀ a : A,
      ι (algebraMap A (FractionRing A) a) = algebraMap P (FractionRing P) (eA.symm a) :=
    fun a => RingHom.congr_fun hι a
  refine ⟨eA p, ?_⟩
  apply ι.injective
  rw [hι_app, eA.symm_apply_apply]
  exact hp

instance instSmoothA : Algebra.Smooth ℂ A := by
  have : Algebra.Smooth ℂ P := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv eA

/-! ### Step 7: Explicit `A`-basis `{1, e1B, e2B}` of `B` -/

noncomputable def eFun : Fin 3 → B := ![1, e1B, e2B]

lemma monomial_mem_A (m : Fin 2 →₀ ℕ) (c : ℂ) (h0 : m 0 % 3 = 0) (h1 : m 1 % 3 = 0) :
    B.mk (monomial m c) (monomial_mem_BSubalg m c (by omega)) ∈ invSubalgebra ℂ G B := by
  rw [mem_A_iff_coeff]
  intro n hn
  rw [B.val_mk, coeff_monomial] at hn
  split_ifs at hn with h
  · subst h; exact h1
  · exact absurd rfl hn

lemma coeff_A_mul_e1B (a : A) (m : Fin 2 →₀ ℕ) (hm : coeff m (a.1.val * e1B.val) ≠ 0) :
    m 1 % 3 = 1 := by
  have he1 : e1B.val = monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (1 : ℂ) := by
    simp [e1B, monomial_fin2_eq]
  rw [he1, mul_comm, coeff_monomial_mul'] at hm
  split_ifs at hm with hle
  · rw [one_mul] at hm
    have hA := (mem_A_coeff_both a _ hm).2
    have h1 : 1 ≤ m 1 := by have := hle 1; simpa using this
    have : m 1 = ((m - (Finsupp.single 0 2 + Finsupp.single 1 1) : Fin 2 →₀ ℕ) 1) + 1 := by
      simp; omega
    omega
  · exact absurd rfl hm

lemma coeff_A_mul_e2B (a : A) (m : Fin 2 →₀ ℕ) (hm : coeff m (a.1.val * e2B.val) ≠ 0) :
    m 1 % 3 = 2 := by
  have he2 : e2B.val = monomial (Finsupp.single 0 1 + Finsupp.single 1 2) (1 : ℂ) := by
    simp [e2B, monomial_fin2_eq]
  rw [he2, mul_comm, coeff_monomial_mul'] at hm
  split_ifs at hm with hle
  · rw [one_mul] at hm
    have hA := (mem_A_coeff_both a _ hm).2
    have h2 : 2 ≤ m 1 := by have := hle 1; simpa using this
    have : m 1 = ((m - (Finsupp.single 0 1 + Finsupp.single 1 2) : Fin 2 →₀ ℕ) 1) + 2 := by
      simp; omega
    omega
  · exact absurd rfl hm

lemma eFun_li : LinearIndependent A eFun := by
  rw [LinearIndependent]
  intro l₁ l₂ h
  let l : Fin 3 →₀ A := l₁ - l₂
  have hl : Finsupp.linearCombination A eFun l = 0 := by
    rw [show l = l₁ - l₂ from rfl, map_sub, h, sub_self]
  have hg' : ∑ i : Fin 3, l i • eFun i = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hl
  have hval : (l 0).1.val + (l 1).1.val * e1B.val + (l 2).1.val * e2B.val = 0 := by
    have := congrArg B.val hg'
    simp only [Fin.sum_univ_three, eFun, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, B.val_add, B.val_zero, Algebra.smul_def, B.val_mul, B.val_one] at this
    simpa [mul_one] using this
  have hg0 : l 0 = 0 := by
    apply Subtype.ext; apply B.ext; ext m
    rw [Subalgebra.coe_zero, B.val_zero, coeff_zero]
    by_contra hm
    have h0 := (mem_A_coeff_both (l 0) m hm).2
    have h1 : coeff m ((l 1).1.val * e1B.val) = 0 := by
      by_contra h; have := coeff_A_mul_e1B (l 1) m h; omega
    have h2 : coeff m ((l 2).1.val * e2B.val) = 0 := by
      by_contra h; have := coeff_A_mul_e2B (l 2) m h; omega
    have hc := congrArg (coeff m) hval
    simp [h1, h2] at hc
    exact hm hc
  have hg1 : l 1 = 0 := by
    apply Subtype.ext; apply B.ext
    have hmul : (l 1).1.val * e1B.val = 0 := by
      ext m
      rw [coeff_zero]
      by_contra hm
      have h1 := coeff_A_mul_e1B (l 1) m hm
      have h0 : coeff m (l 0).1.val = 0 := by rw [hg0]; simp
      have h2 : coeff m ((l 2).1.val * e2B.val) = 0 := by
        by_contra h; have := coeff_A_mul_e2B (l 2) m h; omega
      have hc := congrArg (coeff m) hval
      simp [h0, h2] at hc
      exact hm hc
    have he1_ne : e1B.val ≠ 0 := by
      intro h
      have := congrArg (coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) h
      have he1 : e1B.val = monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (1 : ℂ) := by
        simp [e1B, monomial_fin2_eq]
      rw [he1, coeff_monomial, if_pos rfl, coeff_zero] at this
      exact one_ne_zero this
    exact (mul_eq_zero.mp hmul).resolve_right he1_ne
  have hg2 : l 2 = 0 := by
    apply Subtype.ext; apply B.ext
    have hmul : (l 2).1.val * e2B.val = 0 := by
      rw [hg0, hg1] at hval
      simpa using hval
    have he2_ne : e2B.val ≠ 0 := by
      intro h
      have := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) h
      have he2 : e2B.val = monomial (Finsupp.single 0 1 + Finsupp.single 1 2) (1 : ℂ) := by
        simp [e2B, monomial_fin2_eq]
      rw [he2, coeff_monomial, if_pos rfl, coeff_zero] at this
      exact one_ne_zero this
    exact (mul_eq_zero.mp hmul).resolve_right he2_ne
  have hl0 : l = 0 := by
    apply Finsupp.ext
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  exact sub_eq_zero.mp hl0

lemma eFun_span : ⊤ ≤ Submodule.span A (Set.range eFun) := by
  intro b _
  have hsum : b = ∑ m ∈ b.val.support.attach,
      B.mk (monomial m.1 (coeff m.1 b.val))
        (monomial_mem_BSubalg m.1 (coeff m.1 b.val)
          ((mem_BSubalg_iff_coeff b.val).mp b.mem m.1 (mem_support_iff.mp m.2))) := by
    apply B.ext
    change BValHom b = BValHom (∑ m ∈ b.val.support.attach, _)
    rw [map_sum]
    simp only [BValHom_apply]
    rw [Finset.sum_attach b.val.support (fun m => monomial m (coeff m b.val))]
    exact b.val.as_sum
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => ?_
  have hmod : (m.1 0 + m.1 1) % 3 = 0 :=
    (mem_BSubalg_iff_coeff b.val).mp b.mem m.1 (mem_support_iff.mp m.2)
  have hlt : m.1 1 % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hm1 : m.1 1 % 3
  · have hm0 : m.1 0 % 3 = 0 := by omega
    let a0 : A := ⟨B.mk (monomial m.1 (coeff m.1 b.val)) (monomial_mem_BSubalg _ _ hmod),
      monomial_mem_A m.1 (coeff m.1 b.val) hm0 hm1⟩
    have heq : B.mk (monomial m.1 (coeff m.1 b.val)) (monomial_mem_BSubalg _ _ hmod) =
        a0 • eFun 0 := by
      apply B.ext
      change monomial m.1 (coeff m.1 b.val) = a0.1.val * (1 : P)
      simp [a0]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · have hge0 : 2 ≤ m.1 0 := by omega
    have hge1 : 1 ≤ m.1 1 := by omega
    let m' : Fin 2 →₀ ℕ := Finsupp.single 0 (m.1 0 - 2) + Finsupp.single 1 (m.1 1 - 1)
    have hm'0 : m' 0 % 3 = 0 := by simp [m']; omega
    have hm'1 : m' 1 % 3 = 0 := by simp [m']; omega
    let a1 : A := ⟨B.mk (monomial m' (coeff m.1 b.val)) (monomial_mem_BSubalg _ _ (by omega)),
      monomial_mem_A m' (coeff m.1 b.val) hm'0 hm'1⟩
    have heq : B.mk (monomial m.1 (coeff m.1 b.val)) (monomial_mem_BSubalg _ _ hmod) =
        a1 • eFun 1 := by
      apply B.ext
      change monomial m.1 (coeff m.1 b.val) = monomial m' (coeff m.1 b.val) * e1B.val
      simp only [monomial_fin2_eq, e1B, B.val_mk, m', Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      have h0 : X0 ^ (m.1 0 - 2) * X0 ^ 2 = X0 ^ m.1 0 := by
        rw [← pow_add, Nat.sub_add_cancel hge0]
      have h1 : X1 ^ (m.1 1 - 1) * X1 = X1 ^ m.1 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hge1]
      calc CP (coeff m.1 b.val) * (X0 ^ m.1 0 * X1 ^ m.1 1)
          = CP (coeff m.1 b.val) * ((X0 ^ (m.1 0 - 2) * X0 ^ 2) * (X1 ^ (m.1 1 - 1) * X1)) := by
            rw [h0, h1]
        _ = CP (coeff m.1 b.val) * (X0 ^ (m.1 0 - 2) * X1 ^ (m.1 1 - 1)) * (X0 ^ 2 * X1) := by
            ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · have hge0 : 1 ≤ m.1 0 := by omega
    have hge1 : 2 ≤ m.1 1 := by omega
    let m' : Fin 2 →₀ ℕ := Finsupp.single 0 (m.1 0 - 1) + Finsupp.single 1 (m.1 1 - 2)
    have hm'0 : m' 0 % 3 = 0 := by simp [m']; omega
    have hm'1 : m' 1 % 3 = 0 := by simp [m']; omega
    let a2 : A := ⟨B.mk (monomial m' (coeff m.1 b.val)) (monomial_mem_BSubalg _ _ (by omega)),
      monomial_mem_A m' (coeff m.1 b.val) hm'0 hm'1⟩
    have heq : B.mk (monomial m.1 (coeff m.1 b.val)) (monomial_mem_BSubalg _ _ hmod) =
        a2 • eFun 2 := by
      apply B.ext
      change monomial m.1 (coeff m.1 b.val) = monomial m' (coeff m.1 b.val) * e2B.val
      simp only [monomial_fin2_eq, e2B, B.val_mk, m', Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      have h0 : X0 ^ (m.1 0 - 1) * X0 = X0 ^ m.1 0 := by
        rw [← pow_succ, Nat.sub_add_cancel hge0]
      have h1 : X1 ^ (m.1 1 - 2) * X1 ^ 2 = X1 ^ m.1 1 := by
        rw [← pow_add, Nat.sub_add_cancel hge1]
      calc CP (coeff m.1 b.val) * (X0 ^ m.1 0 * X1 ^ m.1 1)
          = CP (coeff m.1 b.val) * ((X0 ^ (m.1 0 - 1) * X0) * (X1 ^ (m.1 1 - 2) * X1 ^ 2)) := by
            rw [h0, h1]
        _ = CP (coeff m.1 b.val) * (X0 ^ (m.1 0 - 1) * X1 ^ (m.1 1 - 2)) * (X0 * X1 ^ 2) := by
            ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

noncomputable def basisB : Module.Basis (Fin 3) A B :=
  Module.Basis.mk eFun_li eFun_span

@[simp] lemma basisB_zero : basisB 0 = 1 := by simp [basisB, eFun]
@[simp] lemma basisB_one : basisB 1 = e1B := by simp [basisB, eFun]
@[simp] lemma basisB_two : basisB 2 = e2B := by simp [basisB, eFun]

lemma e1B_mul_e1B : e1B * e1B = uA • e2B := by
  apply B.ext; change X0 ^ 2 * X1 * (X0 ^ 2 * X1) = X0 ^ 3 * (X0 * X1 ^ 2); ring

lemma e2B_mul_e2B : e2B * e2B = vA • e1B := by
  apply B.ext; change X0 * X1 ^ 2 * (X0 * X1 ^ 2) = X1 ^ 3 * (X0 ^ 2 * X1); ring

lemma e1B_mul_e2B : e1B * e2B = (uA * vA) • (1 : B) := by
  apply B.ext; change X0 ^ 2 * X1 * (X0 * X1 ^ 2) = X0 ^ 3 * X1 ^ 3 * 1; ring

lemma e2B_mul_e1B : e2B * e1B = (uA * vA) • (1 : B) := by
  rw [mul_comm, e1B_mul_e2B]

instance instFreeAB : Module.Free A B := Module.Free.of_basis basisB
instance instFiniteAB : Module.Finite A B := Module.Finite.of_basis basisB

/-! ### Step 8: `B` is Cohen-Macaulay -/

lemma ringKrullDim_P : ringKrullDim P = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ)]
  simp

lemma ringKrullDim_A : ringKrullDim A = 2 := by
  rw [ringKrullDim_eq_of_ringEquiv eA.toRingEquiv.symm, ringKrullDim_P]

lemma ringKrullDim_B_le : ringKrullDim B ≤ 2 := by
  rw [← ringKrullDim_A]
  exact Order.krullDim_le_of_strictMono
    (fun I : PrimeSpectrum B => ⟨I.asIdeal.comap (algebraMap A B), inferInstance⟩)
    (fun _ _ h => Ideal.IsIntegral.comap_lt_comap h)

lemma isWeaklyRegular_P_pair (a b : ℂ) :
    RingTheory.Sequence.IsWeaklyRegular P [X0 - CP a, X1 - CP b] := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff]
  refine ⟨?_, ?_, RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
  · have hne : (X0 - CP a : P) ≠ 0 := by
      intro h
      have := congrArg (MvPolynomial.eval (fun _ => a + 1)) h
      simp [X0, CP] at this
    exact IsSMulRegular.of_right_eq_zero_of_smul fun {x} hx =>
      (mul_eq_zero.mp (by simpa [smul_eq_mul] using hx)).resolve_left hne
  · intro x y hxy
    let N : Submodule P P := (X0 - CP a) • (⊤ : Submodule P P)
    let mkQ : P →ₗ[P] QuotSMulTop (X0 - CP a) P := Submodule.mkQ N
    have hker : ∀ p : P, mkQ p = 0 ↔ p ∈ Ideal.span ({X0 - CP a} : Set P) := by
      intro p
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Ideal.mem_span_singleton]
      simp only [N, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        smul_eq_mul, dvd_def]
      constructor <;> (rintro ⟨q, hq⟩; exact ⟨q, hq.symm⟩)
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective N x
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective N y
    have hsub0 : mkQ ((X1 - CP b) * (f - g)) = 0 := by
      change mkQ ((X1 - CP b) • (f - g)) = 0
      rw [map_smul, map_sub, smul_sub, sub_eq_zero]
      exact hxy
    have hmem : (X1 - CP b) * (f - g) ∈ Ideal.span ({X0 - CP a} : Set P) :=
      (hker _).mp hsub0
    let φ : P →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![Polynomial.C a, Polynomial.X]
    let ψ : Polynomial ℂ →ₐ[ℂ] P := Polynomial.aeval X1
    have hφ_r0 : φ (X0 - CP a) = 0 := by simp [φ, X0, CP]
    have hφ_r1 : φ (X1 - CP b) = Polynomial.X - Polynomial.C b := by simp [φ, X1, CP]
    have hφ_zero : φ (f - g) = 0 := by
      rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
      have h1 := congrArg φ hq
      rw [map_mul, map_mul, hφ_r0, zero_mul, hφ_r1] at h1
      have hr1_ne : (Polynomial.X - Polynomial.C b : Polynomial ℂ) ≠ 0 := by
        intro h
        have := congrArg (Polynomial.eval (b + 1)) h
        simp at this
      exact (mul_eq_zero.mp h1).resolve_left hr1_ne
    have hsub_mem : ∀ p : P, p - ψ (φ p) ∈ Ideal.span ({X0 - CP a} : Set P) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        simp [φ, ψ]
      | add p q hp hq =>
        rw [map_add, map_add]
        have : (p + q) - (ψ (φ p) + ψ (φ q)) = (p - ψ (φ p)) + (q - ψ (φ q)) := by ring
        rw [this]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        fin_cases i
        · dsimp only
          change p * X0 - ψ (φ (p * X0)) ∈ _
          have hstep : p * X0 - ψ (φ (p * X0)) =
              (p - ψ (φ p)) * CP a + p * (X0 - CP a) := by
            have hX0 : ψ (φ X0) = CP a := by simp [φ, ψ, X0, CP]
            rw [map_mul, map_mul, hX0]
            ring
          rw [hstep]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
            (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
        · dsimp only
          change p * X1 - ψ (φ (p * X1)) ∈ _
          have hstep : p * X1 - ψ (φ (p * X1)) = (p - ψ (φ p)) * X1 := by
            have hX1 : ψ (φ X1) = X1 := by simp [φ, ψ, X1]
            rw [map_mul, map_mul, hX1]
            ring
          rw [hstep]
          exact Ideal.mul_mem_right _ _ hp
    have hfg_mem : f - g ∈ Ideal.span ({X0 - CP a} : Set P) := by
      have := hsub_mem (f - g)
      rw [hφ_zero, map_zero, sub_zero] at this
      exact this
    apply sub_eq_zero.mp
    change mkQ f - mkQ g = 0
    rw [← map_sub, hker]
    exact hfg_mem

lemma isWeaklyRegular_A_pair (a b : ℂ) :
    RingTheory.Sequence.IsWeaklyRegular A [eA (X0 - CP a), eA (X1 - CP b)] := by
  have hP := isWeaklyRegular_P_pair a b
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    at hP ⊢
  refine ⟨?_, ?_, RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
  · intro x y hxy
    apply eA.symm.injective
    apply hP.1
    have := congrArg eA.symm hxy
    simpa [smul_eq_mul] using this
  · intro x y hxy
    let NA : Submodule A A := (eA (X0 - CP a)) • (⊤ : Submodule A A)
    let NP : Submodule P P := (X0 - CP a) • (⊤ : Submodule P P)
    let mkQA : A →ₗ[A] QuotSMulTop (eA (X0 - CP a)) A := Submodule.mkQ NA
    let mkQP : P →ₗ[P] QuotSMulTop (X0 - CP a) P := Submodule.mkQ NP
    have hkerA : ∀ t : A, mkQA t = 0 ↔ t ∈ Ideal.span ({eA (X0 - CP a)} : Set A) := by
      intro t
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Ideal.mem_span_singleton]
      simp only [NA, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        smul_eq_mul, dvd_def]
      constructor <;> (rintro ⟨q, hq⟩; exact ⟨q, hq.symm⟩)
    have hkerP : ∀ t : P, mkQP t = 0 ↔ t ∈ Ideal.span ({X0 - CP a} : Set P) := by
      intro t
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Ideal.mem_span_singleton]
      simp only [NP, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        smul_eq_mul, dvd_def]
      constructor <;> (rintro ⟨q, hq⟩; exact ⟨q, hq.symm⟩)
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective NA x
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective NA y
    have hsub0 : mkQA (eA (X1 - CP b) * (f - g)) = 0 := by
      have h1 : mkQA (eA (X1 - CP b) • (f - g)) =
          eA (X1 - CP b) • mkQA f - eA (X1 - CP b) • mkQA g := by
        rw [mkQA.map_smul, mkQA.map_sub, smul_sub]
      change mkQA (eA (X1 - CP b) • (f - g)) = 0
      rw [h1, sub_eq_zero]
      exact hxy
    have hmemA : eA (X1 - CP b) * (f - g) ∈ Ideal.span ({eA (X0 - CP a)} : Set A) :=
      (hkerA _).mp hsub0
    rcases Ideal.mem_span_singleton.mp hmemA with ⟨q, hq⟩
    have hqP : (X1 - CP b) * (eA.symm f - eA.symm g) = (X0 - CP a) * eA.symm q := by
      have := congrArg eA.symm hq
      simpa [map_mul, map_sub] using this
    have hquot : (X1 - CP b) • mkQP (eA.symm f) = (X1 - CP b) • mkQP (eA.symm g) := by
      apply sub_eq_zero.mp
      rw [← smul_sub, ← map_sub, ← map_smul]
      change mkQP ((X1 - CP b) * (eA.symm f - eA.symm g)) = 0
      rw [hkerP, hqP]
      exact Ideal.mem_span_singleton.mpr ⟨eA.symm q, rfl⟩
    have hEqP : mkQP (eA.symm f) = mkQP (eA.symm g) := hP.2.1 hquot
    have hsubP : eA.symm f - eA.symm g ∈ Ideal.span ({X0 - CP a} : Set P) := by
      rw [← hkerP, map_sub, sub_eq_zero]
      exact hEqP
    rcases Ideal.mem_span_singleton.mp hsubP with ⟨c, hc⟩
    have hsubA : f - g = eA (X0 - CP a) * eA c := by
      have := congrArg eA hc
      simpa [map_mul, map_sub] using this
    apply sub_eq_zero.mp
    change mkQA f - mkQA g = 0
    rw [← map_sub, hkerA, hsubA]
    exact Ideal.mem_span_singleton.mpr ⟨eA c, rfl⟩

lemma isCohenMacaulay_B : IsCohenMacaulayRing B := by
  refine ⟨Algebra.FiniteType.isNoetherianRing ℂ B, fun p hp => ?_⟩
  let Bp := Localization.AtPrime p
  have : IsLocalRing Bp := IsLocalization.AtPrime.isLocalRing Bp p
  have : Nontrivial Bp := IsLocalization.AtPrime.nontrivial Bp p
  have hdim_eq : ringKrullDim Bp = (p.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height p Bp
  have hleB : (p.height : WithBot ℕ∞) ≤ ringKrullDim B :=
    p.height_le_ringKrullDim_of_ne_top hp.ne_top
  have hle2 : p.height ≤ 2 := by
    have : (p.height : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := hleB.trans ringKrullDim_B_le
    exact WithBot.coe_le_coe.mp this
  have hcases : p.height = 0 ∨ p.height = 1 ∨ p.height = 2 := by
    rcases (ENat.le_natCast_iff.mp hle2) with ⟨k, hk, hk2⟩
    interval_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
  rcases hcases with h0 | h1 | h2
  · refine ⟨[], by simp, ?_, ?_⟩
    · simpa using RingTheory.Sequence.IsWeaklyRegular.isRegular_of_isLocalization_of_mem
        Bp p (rs := []) (RingTheory.Sequence.IsWeaklyRegular.nil B B) (by simp)
    · rw [hdim_eq, h0]; rfl
  · have hne : p ≠ ⊥ := Ideal.ne_bot_of_height_eq_one h1
    obtain ⟨x, hxp, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hw : RingTheory.Sequence.IsWeaklyRegular B [x] := by
      rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
      refine ⟨IsSMulRegular.of_right_eq_zero_of_smul fun {y} hy =>
        (mul_eq_zero.mp (by simpa [smul_eq_mul] using hy)).resolve_left hx0,
        RingTheory.Sequence.IsWeaklyRegular.nil B (QuotSMulTop x B)⟩
    refine ⟨[algebraMap B Bp x], ?_, ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Bp p x).mpr hxp
    · simpa using hw.isRegular_of_isLocalization_of_mem Bp p (by simpa)
    · rw [hdim_eq, h1]; rfl
  · have hdimB : ringKrullDim B = 2 :=
      le_antisymm ringKrullDim_B_le (by simpa [h2] using hleB)
    have : FiniteRingKrullDim B := by
      rw [finiteRingKrullDim_iff_ne_bot_and_top, hdimB]
      exact ⟨by decide, by decide⟩
    have hpMax : p.IsMaximal :=
      Ideal.isMaximal_of_height_eq_ringKrullDim (by rw [h2, hdimB]; rfl)
    have hqMax : (p.comap (algebraMap A B)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal p
    have hq'Max : ((p.comap (algebraMap A B)).comap eA.toRingHom).IsMaximal :=
      (Ideal.isMaximal_comap_iff_of_bijective eA.toRingHom eA.bijective).mpr hqMax
    obtain ⟨pt, hpt⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hq'Max
    have hr0_mem : algebraMap A B (eA (X0 - CP (pt 0))) ∈ p := by
      have : X0 - CP (pt 0) ∈ (p.comap (algebraMap A B)).comap eA.toRingHom := by
        rw [hpt, MvPolynomial.mem_vanishingIdeal_singleton_iff]
        simp [X0, CP]
      exact this
    have hr1_mem : algebraMap A B (eA (X1 - CP (pt 1))) ∈ p := by
      have : X1 - CP (pt 1) ∈ (p.comap (algebraMap A B)).comap eA.toRingHom := by
        rw [hpt, MvPolynomial.mem_vanishingIdeal_singleton_iff]
        simp [X1, CP]
      exact this
    have hwA := isWeaklyRegular_A_pair (pt 0) (pt 1)
    have hwB : RingTheory.Sequence.IsWeaklyRegular B
        [algebraMap A B (eA (X0 - CP (pt 0))), algebraMap A B (eA (X1 - CP (pt 1)))] := by
      simpa using hwA.of_flat (S := B)
    let rs : List Bp := ([algebraMap A B (eA (X0 - CP (pt 0))),
      algebraMap A B (eA (X1 - CP (pt 1)))]).map (algebraMap B Bp)
    refine ⟨rs, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_map.mp hr with ⟨b, hb, rfl⟩
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff Bp p]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hr0_mem
      · exact hr1_mem
    · exact hwB.isRegular_of_isLocalization_of_mem Bp p (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hr0_mem
        · exact hr1_mem)
    · rw [hdim_eq, h2]; rfl

/-! ### Step 9: Étale outside `V(uA * vA)` -/

noncomputable def t0 : A := uA * vA

lemma uA_ne_zero : uA ≠ 0 := by
  intro h
  have := congrArg (fun a : A => coeff (Finsupp.single 0 3) a.1.val) h
  have hu : uA.1.val = monomial (Finsupp.single 0 3) (1 : ℂ) := by
    simp [uA, uB, monomial_fin2_eq]
  rw [hu, coeff_monomial, if_pos rfl] at this
  simp at this

lemma vA_ne_zero : vA ≠ 0 := by
  intro h
  have := congrArg (fun a : A => coeff (Finsupp.single 1 3) a.1.val) h
  have hv : vA.1.val = monomial (Finsupp.single 1 3) (1 : ℂ) := by
    simp [vA, vB, monomial_fin2_eq]
  rw [hv, coeff_monomial, if_pos rfl] at this
  simp at this

lemma t0_mem_nonZeroDivisors : t0 ∈ nonZeroDivisors A :=
  mem_nonZeroDivisors_of_ne_zero (mul_ne_zero uA_ne_zero vA_ne_zero)

section EtaleAway

abbrev At : Type := Localization.Away t0
abbrev Bt : Type := Localization.Away (algebraMap A B t0)

noncomputable local instance instAlgAtBt : Algebra At Bt :=
  (Localization.awayMap (algebraMap A B) t0).toAlgebra

local instance instTowerAAtBt : IsScalarTower A At Bt :=
  IsScalarTower.of_algebraMap_eq' (by
    ext a
    exact (IsLocalization.map_eq (M := Submonoid.powers t0)
      (T := Submonoid.powers (algebraMap A B t0))
      (S := At) (Q := Bt) (g := algebraMap A B)
      (fun x hx => by rcases hx with ⟨n, rfl⟩; exact ⟨n, (map_pow (algebraMap A B) t0 n).symm⟩)
      a).symm)

local instance instIsLocAtBt :
    IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers t0)) Bt := by
  have hsub : Algebra.algebraMapSubmonoid B (Submonoid.powers t0) =
      Submonoid.powers (algebraMap A B t0) :=
    Submonoid.map_powers (algebraMap A B) t0
  rw [hsub]
  infer_instance

noncomputable def basisBt : Module.Basis (Fin 3) At Bt :=
  basisB.localizationLocalization At (Submonoid.powers t0) Bt

noncomputable def ut : At := algebraMap A At uA
noncomputable def vt : At := algebraMap A At vA
noncomputable def invt : At := ↑(IsLocalization.Away.algebraMap_isUnit (S := At) t0).unit⁻¹
noncomputable def utInv : At := vt * invt
noncomputable def vtInv : At := ut * invt
noncomputable def c0 : At := ut ^ 2 * vt
noncomputable def c0Inv : At := utInv ^ 2 * vtInv
noncomputable def e1t : Bt := algebraMap B Bt e1B
noncomputable def e2t : Bt := algebraMap B Bt e2B

lemma hutvt : ut * vt * invt = 1 := by
  have hmul : ut * vt = algebraMap A At t0 := (map_mul _ _ _).symm
  rw [hmul]
  exact (IsLocalization.Away.algebraMap_isUnit (S := At) t0).mul_val_inv

lemma hut : ut * utInv = 1 := by
  calc ut * (vt * invt) = ut * vt * invt := (mul_assoc _ _ _).symm
    _ = 1 := hutvt

lemma hvt : vt * vtInv = 1 := by
  calc vt * (ut * invt) = ut * vt * invt := by ring
    _ = 1 := hutvt

lemma hc0 : c0 * c0Inv = 1 := by
  calc (ut ^ 2 * vt) * (utInv ^ 2 * vtInv)
      = (ut * utInv) ^ 2 * (vt * vtInv) := by ring
    _ = 1 := by rw [hut, hvt]; ring

noncomputable def P_et : StandardEtalePair At where
  f := Polynomial.X ^ 3 - Polynomial.C c0
  monic_f := Polynomial.monic_X_pow_sub_C c0 (by norm_num)
  g := 1
  cond := by
    let inv3 : At := algebraMap A At (algebraMap ℂ A (1 / 3 : ℂ))
    have h3 : (3 : At) * inv3 = 1 := by
      have h1 : algebraMap ℂ A 3 * algebraMap ℂ A (1 / 3 : ℂ) = 1 := by
        rw [← map_mul]; norm_num
      have h2 := congrArg (algebraMap A At) h1
      have h3eq : (3 : At) = algebraMap A At (algebraMap ℂ A 3) := by
        rw [map_ofNat, map_ofNat]
      rw [h3eq]
      simpa [inv3] using h2
    refine ⟨Polynomial.C (inv3 * c0Inv) * Polynomial.X, -Polynomial.C c0Inv, 1, ?_⟩
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero, Nat.cast_ofNat, pow_one]
    have h3c : (3 : Polynomial At) * Polynomial.C (inv3 * c0Inv) = Polynomial.C c0Inv := by
      rw [show (3 : Polynomial At) = Polynomial.C (3 : At) from (map_ofNat Polynomial.C 3).symm,
        ← map_mul, ← mul_assoc, h3, one_mul]
    calc (3 * Polynomial.X ^ 2) * (Polynomial.C (inv3 * c0Inv) * Polynomial.X) +
          (Polynomial.X ^ 3 - Polynomial.C c0) * -Polynomial.C c0Inv
        = (3 * Polynomial.C (inv3 * c0Inv)) * Polynomial.X ^ 3 -
          Polynomial.C c0Inv * Polynomial.X ^ 3 + Polynomial.C c0 * Polynomial.C c0Inv := by ring
      _ = 1 := by rw [h3c, ← Polynomial.C_mul, hc0, map_one]; ring

lemma he1t_sq : e1t * e1t = ut • e2t := by
  have h := congrArg (algebraMap B Bt) e1B_mul_e1B
  rw [map_mul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B Bt,
    IsScalarTower.algebraMap_apply A At Bt] at h
  rw [Algebra.smul_def]
  exact h

lemma he2t_sq : e2t * e2t = vt • e1t := by
  have h := congrArg (algebraMap B Bt) e2B_mul_e2B
  rw [map_mul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B Bt,
    IsScalarTower.algebraMap_apply A At Bt] at h
  rw [Algebra.smul_def]
  exact h

lemma he1t_e2t : e1t * e2t = (ut * vt) • (1 : Bt) := by
  have h := congrArg (algebraMap B Bt) e1B_mul_e2B
  rw [map_mul, Algebra.smul_def, map_mul, map_one, ← IsScalarTower.algebraMap_apply A B Bt,
    IsScalarTower.algebraMap_apply A At Bt, map_mul] at h
  rw [Algebra.smul_def]
  exact h

lemma he1t_cube : e1t ^ 3 = algebraMap At Bt c0 := by
  calc e1t ^ 3 = (e1t * e1t) * e1t := by ring
    _ = (ut • e2t) * e1t := by rw [he1t_sq]
    _ = ut • (e1t * e2t) := by rw [smul_mul_assoc, mul_comm e2t e1t]
    _ = ut • ((ut * vt) • (1 : Bt)) := by rw [he1t_e2t]
    _ = (ut ^ 2 * vt) • (1 : Bt) := by rw [smul_smul]; ring_nf
    _ = algebraMap At Bt c0 := by rw [Algebra.smul_def, mul_one]; rfl

lemma hHasMap_e1t : P_et.HasMap e1t := by
  refine ⟨?_, ?_⟩
  · change Polynomial.aeval e1t (Polynomial.X ^ 3 - Polynomial.C c0) = 0
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, he1t_cube, sub_self]
  · change IsUnit (Polynomial.aeval e1t (1 : Polynomial At))
    rw [map_one]
    exact isUnit_one

lemma hPX_cube : P_et.X ^ 3 = algebraMap At P_et.Ring c0 := by
  have h0 : Polynomial.aeval P_et.X (Polynomial.X ^ 3 - Polynomial.C c0) = 0 := P_et.hasMap_X.1
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
  exact h0

lemma basisBt_0 : basisBt 0 = 1 := by
  rw [basisBt, Module.Basis.localizationLocalization_apply, basisB_zero, map_one]

lemma basisBt_1 : basisBt 1 = e1t := by
  rw [basisBt, Module.Basis.localizationLocalization_apply, basisB_one]; rfl

lemma basisBt_2 : basisBt 2 = e2t := by
  rw [basisBt, Module.Basis.localizationLocalization_apply, basisB_two]; rfl

noncomputable def ψLin : Bt →ₗ[At] P_et.Ring :=
  basisBt.constr At ![1, P_et.X, utInv • P_et.X ^ 2]

lemma hψ0 : ψLin 1 = 1 := by rw [← basisBt_0, ψLin, Module.Basis.constr_basis]; rfl
lemma hψ1 : ψLin e1t = P_et.X := by rw [← basisBt_1, ψLin, Module.Basis.constr_basis]; rfl
lemma hψ2 : ψLin e2t = utInv • P_et.X ^ 2 := by
  rw [← basisBt_2, ψLin, Module.Basis.constr_basis]; rfl

lemma hψ_mul_basis (i j : Fin 3) :
    ψLin (basisBt i * basisBt j) = ψLin (basisBt i) * ψLin (basisBt j) := by
  match i, j with
  | 0, 0 => rw [basisBt_0, one_mul, hψ0, one_mul]
  | 0, 1 => rw [basisBt_0, basisBt_1, one_mul, hψ0, one_mul]
  | 0, 2 => rw [basisBt_0, basisBt_2, one_mul, hψ0, one_mul]
  | 1, 0 => rw [basisBt_0, basisBt_1, mul_one, hψ0, mul_one]
  | 1, 1 => rw [basisBt_1, he1t_sq, map_smul, hψ2, hψ1, smul_smul, hut, one_smul, sq]
  | 1, 2 =>
    rw [basisBt_1, basisBt_2, he1t_e2t, map_smul, hψ0, hψ1, hψ2, mul_smul_comm, ← pow_succ',
      hPX_cube, Algebra.smul_def, Algebra.smul_def, mul_one, ← map_mul]
    exact congrArg (algebraMap At P_et.Ring) (by
      calc ut * vt = (ut * utInv) * (ut * vt) := by rw [hut, one_mul]
        _ = utInv * c0 := by dsimp only [c0]; ring)
  | 2, 0 => rw [basisBt_0, basisBt_2, mul_one, hψ0, mul_one]
  | 2, 1 =>
    rw [basisBt_2, basisBt_1, mul_comm e2t e1t, he1t_e2t, map_smul, hψ0, hψ1, hψ2, smul_mul_assoc,
      ← pow_succ, hPX_cube, Algebra.smul_def, Algebra.smul_def, mul_one, ← map_mul]
    exact congrArg (algebraMap At P_et.Ring) (by
      calc ut * vt = (ut * utInv) * (ut * vt) := by rw [hut, one_mul]
        _ = utInv * c0 := by dsimp only [c0]; ring)
  | 2, 2 =>
    rw [basisBt_2, he2t_sq, map_smul, hψ1, hψ2, smul_mul_smul_comm,
      show P_et.X ^ 2 * P_et.X ^ 2 = P_et.X ^ 3 * P_et.X by ring, hPX_cube,
      ← Algebra.smul_def, smul_smul]
    congr 1
    calc vt = (ut * utInv) ^ 2 * vt := by rw [hut, one_pow, one_mul]
      _ = utInv * utInv * c0 := by dsimp only [c0]; ring

lemma hψ_mul (x y : Bt) : ψLin (x * y) = ψLin x * ψLin y := by
  rw [← basisBt.sum_repr x, ← basisBt.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg ((basisBt.repr y) i • ·) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hψ_mul_basis]

noncomputable def ψAlg : Bt →ₐ[At] P_et.Ring :=
  AlgHom.ofLinearMap ψLin hψ0 hψ_mul

lemma etale_away_t0 :
    letI : Algebra (Localization.Away t0) (Localization.Away (algebraMap A B t0)) :=
      (Localization.awayMap (algebraMap A B) t0).toAlgebra
    Algebra.Etale (Localization.Away t0) (Localization.Away (algebraMap A B t0)) := by
  have hleft : ψAlg.comp (P_et.lift e1t hHasMap_e1t) = AlgHom.id At P_et.Ring := by
    apply P_et.hom_ext
    rw [AlgHom.comp_apply, AlgHom.id_apply, StandardEtalePair.lift_X]
    exact hψ1
  have hright : (P_et.lift e1t hHasMap_e1t).comp ψAlg = AlgHom.id At Bt := by
    apply AlgHom.toLinearMap_injective
    apply basisBt.ext
    intro i
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.id_apply]
    match i with
    | 0 => rw [basisBt_0, map_one, map_one]
    | 1 =>
      rw [basisBt_1]
      have h1 : ψAlg e1t = P_et.X := hψ1
      rw [h1, StandardEtalePair.lift_X]
    | 2 =>
      rw [basisBt_2]
      have h2 : ψAlg e2t = utInv • P_et.X ^ 2 := hψ2
      rw [h2, map_smul, map_pow, StandardEtalePair.lift_X, sq, he1t_sq, smul_smul,
        mul_comm utInv ut, hut, one_smul]
  have hbij : Function.Bijective (P_et.lift e1t hHasMap_e1t) :=
    (AlgEquiv.ofAlgHom (P_et.lift e1t hHasMap_e1t) ψAlg hright hleft).bijective
  have : Algebra.IsStandardEtale At Bt := ⟨⟨⟨P_et, e1t, hHasMap_e1t, hbij⟩⟩⟩
  infer_instance

end EtaleAway

/-! ### Step 10: Trace, Discriminant, Different, and Norm contradiction -/

lemma isLocalization_fractionRing :
    IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) (FractionRing B) := by
  classical
  let M := Algebra.algebraMapSubmonoid B (nonZeroDivisors A)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, a, ha, rfl⟩
    rw [isUnit_iff_ne_zero]
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have hb0 : algebraMap A B a ≠ 0 := by
      intro h; exact ha0 (Subtype.ext h)
    exact (map_ne_zero_iff (algebraMap B (FractionRing B))
      (IsFractionRing.injective B (FractionRing B))).mpr hb0
  · intro z
    obtain ⟨n, d, hd0, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd0
    have hint : IsIntegral A d := Algebra.IsIntegral.isIntegral d
    obtain ⟨q, hq_monic, hq_eval⟩ := hint
    let S : Set ℕ := {k : ℕ | ∃ f : Polynomial A, f ≠ 0 ∧ f.natDegree = k ∧
      Polynomial.aeval d f = 0}
    have hS : S.Nonempty := ⟨q.natDegree, q, hq_monic.ne_zero, rfl, hq_eval⟩
    let k := Nat.find hS
    obtain ⟨f, hf_ne, hf_deg, hf_eval⟩ := Nat.find_spec hS
    have hf0_ne : f.coeff 0 ≠ 0 := by
      intro hc0
      have hdiv : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr hc0
      rcases hdiv with ⟨g, hg⟩
      have hg_ne : g ≠ 0 := by rintro rfl; simp at hg; exact hf_ne hg
      have hg_eval : Polynomial.aeval d g = 0 := by
        have h1 := congrArg (Polynomial.aeval d) hg
        rw [hf_eval, map_mul, Polynomial.aeval_X] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hd_ne
      have hg_deg : g.natDegree < Nat.find hS := by
        rw [← hf_deg, hg, Polynomial.natDegree_X_mul hg_ne]
        exact Nat.lt_succ_self _
      exact Nat.find_min hS hg_deg ⟨g, hg_ne, rfl, hg_eval⟩
    have hf_split : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX := by
      rw [add_comm]
      exact (Polynomial.X_mul_divX_add f).symm
    have hmul : d * (-(Polynomial.aeval d f.divX)) = algebraMap A B (f.coeff 0) := by
      have h1 := congrArg (Polynomial.aeval d) hf_split
      rw [hf_eval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h1
      rw [mul_neg]
      linear_combination h1
    let d' : B := -(Polynomial.aeval d f.divX)
    let m : M := ⟨algebraMap A B (f.coeff 0), f.coeff 0, mem_nonZeroDivisors_of_ne_zero hf0_ne, rfl⟩
    refine ⟨⟨n * d', m⟩, ?_⟩
    have hd_inv : algebraMap B (FractionRing B) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).mpr hd_ne
    have hmulK : algebraMap B (FractionRing B) d * algebraMap B (FractionRing B) d' =
        algebraMap B (FractionRing B) m.1 := by
      rw [← map_mul, hmul]
    rw [div_mul_eq_mul_div, ← hmulK, mul_div_assoc, mul_div_cancel_left₀ _ hd_inv, map_mul]
  · intro x y hxy
    exact ⟨1, by rw [IsFractionRing.injective B (FractionRing B) hxy]⟩

section TraceAndNorm

noncomputable local instance instLiftAlgAB : Algebra (FractionRing A) (FractionRing B) :=
  FractionRing.liftAlgebra A (FractionRing B)

local instance instScalarTowerFracAB : IsScalarTower A (FractionRing A) (FractionRing B) :=
  FractionRing.isScalarTower_liftAlgebra A (FractionRing B)

local instance instIsLocFracB :
    IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) (FractionRing B) :=
  isLocalization_fractionRing

noncomputable def basisK : Module.Basis (Fin 3) (FractionRing A) (FractionRing B) :=
  basisB.localizationLocalization (FractionRing A) (nonZeroDivisors A) (FractionRing B)

lemma finrank_frac : Module.finrank (FractionRing A) (FractionRing B) = 3 := by
  rw [Module.finrank_eq_card_basis basisK, Fintype.card_fin]

lemma trace_one_K :
    Algebra.trace (FractionRing A) (FractionRing B) (algebraMap B (FractionRing B) 1) = 3 := by
  rw [Algebra.trace_eq_matrix_trace basisK, map_one, map_one, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat]

lemma trace_e1B_K :
    Algebra.trace (FractionRing A) (FractionRing B) (algebraMap B (FractionRing B) e1B) = 0 := by
  rw [Algebra.trace_eq_matrix_trace basisK, Matrix.trace, Fin.sum_univ_three]
  have h0 : Algebra.leftMulMatrix basisK (algebraMap B (FractionRing B) e1B) 0 0 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, basisK, Module.Basis.localizationLocalization_apply,
      basisB_zero, map_one, mul_one, Module.Basis.localizationLocalization_repr_algebraMap]
    have : basisB.repr e1B 0 = 0 := by rw [← basisB_one, basisB.repr_self]; simp
    rw [this, map_zero]
  have h1 : Algebra.leftMulMatrix basisK (algebraMap B (FractionRing B) e1B) 1 1 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, basisK, Module.Basis.localizationLocalization_apply,
      basisB_one, ← map_mul, e1B_mul_e1B, Module.Basis.localizationLocalization_repr_algebraMap]
    have : basisB.repr (uA • e2B) 1 = 0 := by
      rw [map_smul, ← basisB_two, basisB.repr_self]; simp
    rw [this, map_zero]
  have h2 : Algebra.leftMulMatrix basisK (algebraMap B (FractionRing B) e1B) 2 2 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, basisK, Module.Basis.localizationLocalization_apply,
      basisB_two, ← map_mul, e1B_mul_e2B, Module.Basis.localizationLocalization_repr_algebraMap]
    have : basisB.repr ((uA * vA) • (1 : B)) 2 = 0 := by
      rw [map_smul, ← basisB_zero, basisB.repr_self]; simp
    rw [this, map_zero]
  simp only [Matrix.diag_apply, h0, h1, h2, add_zero]

lemma trace_e2B_K :
    Algebra.trace (FractionRing A) (FractionRing B) (algebraMap B (FractionRing B) e2B) = 0 := by
  rw [Algebra.trace_eq_matrix_trace basisK, Matrix.trace, Fin.sum_univ_three]
  have h0 : Algebra.leftMulMatrix basisK (algebraMap B (FractionRing B) e2B) 0 0 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, basisK, Module.Basis.localizationLocalization_apply,
      basisB_zero, map_one, mul_one, Module.Basis.localizationLocalization_repr_algebraMap]
    have : basisB.repr e2B 0 = 0 := by rw [← basisB_two, basisB.repr_self]; simp
    rw [this, map_zero]
  have h1 : Algebra.leftMulMatrix basisK (algebraMap B (FractionRing B) e2B) 1 1 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, basisK, Module.Basis.localizationLocalization_apply,
      basisB_one, ← map_mul, e2B_mul_e1B, Module.Basis.localizationLocalization_repr_algebraMap]
    have : basisB.repr ((uA * vA) • (1 : B)) 1 = 0 := by
      rw [map_smul, ← basisB_zero, basisB.repr_self]; simp
    rw [this, map_zero]
  have h2 : Algebra.leftMulMatrix basisK (algebraMap B (FractionRing B) e2B) 2 2 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, basisK, Module.Basis.localizationLocalization_apply,
      basisB_two, ← map_mul, e2B_mul_e2B, Module.Basis.localizationLocalization_repr_algebraMap]
    have : basisB.repr (vA • e1B) 2 = 0 := by
      rw [map_smul, ← basisB_one, basisB.repr_self]; simp
    rw [this, map_zero]
  simp only [Matrix.diag_apply, h0, h1, h2, add_zero]

lemma trace_smul_K (a : A) (b : B) :
    Algebra.trace (FractionRing A) (FractionRing B) (algebraMap B (FractionRing B) (a • b)) =
      algebraMap A (FractionRing A) a *
        Algebra.trace (FractionRing A) (FractionRing B) (algebraMap B (FractionRing B) b) := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B (FractionRing B),
    IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B), ← Algebra.smul_def,
    map_smul, smul_eq_mul]

lemma mem_discriminantIdeal_u2v2 : uA ^ 2 * vA ^ 2 ∈ discriminantIdeal A B := by
  have hdiscr_val :
      Algebra.discr (FractionRing A) (fun i : Fin 3 => algebraMap B (FractionRing B) (basisB i)) =
        algebraMap A (FractionRing A) (-27 * uA ^ 2 * vA ^ 2) := by
    rw [Algebra.discr_def, Matrix.det_fin_three]
    have hm : ∀ i j : Fin 3,
        Algebra.traceMatrix (FractionRing A)
            (fun k : Fin 3 => algebraMap B (FractionRing B) (basisB k)) i j =
          Algebra.trace (FractionRing A) (FractionRing B)
            (algebraMap B (FractionRing B) (basisB i * basisB j)) := by
      intro i j
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, map_mul]
    simp only [hm, basisB_zero, basisB_one, basisB_two, one_mul, mul_one, e1B_mul_e1B,
      e2B_mul_e2B, e1B_mul_e2B, e2B_mul_e1B, trace_smul_K, trace_one_K, trace_e1B_K, trace_e2B_K]
    simp only [map_mul, map_pow, map_neg, map_ofNat]
    ring
  have h27 : -27 * uA ^ 2 * vA ^ 2 ∈ discriminantIdeal A B := by
    apply Ideal.subset_span
    refine ⟨fun i => basisB (Fin.cast finrank_frac i), ?_⟩
    let e : Fin (Module.finrank (FractionRing A) (FractionRing B)) ≃ Fin 3 :=
      finCongr finrank_frac
    have hdet :
        Algebra.discr (FractionRing A)
          (fun i => algebraMap B (FractionRing B) (basisB (e i))) =
        Algebra.discr (FractionRing A)
          (fun i : Fin 3 => algebraMap B (FractionRing B) (basisB i)) := by
      rw [Algebra.discr_def, Algebra.discr_def]
      have hre : Matrix.reindex e.symm e.symm
          (Algebra.traceMatrix (FractionRing A)
            (fun i : Fin 3 => algebraMap B (FractionRing B) (basisB i))) =
          Algebra.traceMatrix (FractionRing A)
            (fun i => algebraMap B (FractionRing B) (basisB (e i))) := by
        ext i j
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, Algebra.traceMatrix_apply]
      rw [← hre, Matrix.det_reindex_self]
    simpa [e] using hdiscr_val.symm.trans hdet.symm
  have hmul : algebraMap ℂ A (-1 / 27 : ℂ) * (-27 * uA ^ 2 * vA ^ 2) = uA ^ 2 * vA ^ 2 := by
    have h1 : algebraMap ℂ A (-1 / 27 : ℂ) * (-27 : A) = 1 := by
      have : (-27 : A) = algebraMap ℂ A (-27 : ℂ) := by rw [map_neg, map_ofNat]
      rw [this, ← map_mul]
      norm_num
    calc algebraMap ℂ A (-1 / 27 : ℂ) * (-27 * uA ^ 2 * vA ^ 2)
        = (algebraMap ℂ A (-1 / 27 : ℂ) * -27) * (uA ^ 2 * vA ^ 2) := by ring
      _ = uA ^ 2 * vA ^ 2 := by rw [h1, one_mul]
  rw [← hmul]
  exact Ideal.mul_mem_left _ _ h27

lemma three_uv_ne_zero : (3 * uA * vA : A) ≠ 0 := by
  have h3 : (3 : A) ≠ 0 := by
    have : (3 : A) = algebraMap ℂ A (3 : ℂ) := (map_ofNat (algebraMap ℂ A) 3).symm
    rw [this]
    exact (map_ne_zero_iff _ (algebraMap ℂ A).injective).mpr (by norm_num)
  exact mul_ne_zero (mul_ne_zero h3 uA_ne_zero) vA_ne_zero

lemma basisB_expand (b : B) :
    b = basisB.repr b 0 • (1 : B) + basisB.repr b 1 • e1B + basisB.repr b 2 • e2B := by
  have h := (basisB.sum_repr b).symm
  rw [Fin.sum_univ_three, basisB_zero, basisB_one, basisB_two] at h
  exact h

lemma traceDual_mem_x1 :
    algebraMap B (FractionRing B) e1B / algebraMap A (FractionRing B) (3 * uA * vA) ∈
      Submodule.traceDual A (FractionRing A) (1 : Submodule B (FractionRing B)) := by
  have h3uvK_ne : algebraMap A (FractionRing A) (3 * uA * vA) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr three_uv_ne_zero
  have hdK_eq : algebraMap A (FractionRing B) (3 * uA * vA) =
      algebraMap (FractionRing A) (FractionRing B)
        (algebraMap A (FractionRing A) (3 * uA * vA)) :=
    IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B) _
  rw [Submodule.mem_traceDual]
  intro y hy
  rcases Submodule.mem_one.mp hy with ⟨b, rfl⟩
  rw [Algebra.traceForm_apply, basisB_expand b]
  have hdiv : ∀ z : FractionRing B,
      (algebraMap B (FractionRing B) e1B / algebraMap A (FractionRing B) (3 * uA * vA)) * z =
        (algebraMap A (FractionRing A) (3 * uA * vA))⁻¹ •
          (algebraMap B (FractionRing B) e1B * z) := by
    intro z
    rw [hdK_eq]
    simp only [div_eq_inv_mul, Algebra.smul_def, map_inv₀]
    ring
  rw [hdiv, map_smul, smul_eq_mul]
  simp only [map_add, mul_add, ← map_mul, mul_smul_comm, mul_one, e1B_mul_e1B, e1B_mul_e2B,
    trace_smul_K, trace_one_K, trace_e1B_K, trace_e2B_K, mul_zero, add_zero, zero_add]
  refine ⟨basisB.repr b 2, ?_⟩
  have h3uv_eq : algebraMap A (FractionRing A) (uA * vA) * 3 =
      algebraMap A (FractionRing A) (3 * uA * vA) := by
    simp only [map_mul, map_ofNat]; ring
  rw [h3uv_eq, mul_comm (algebraMap A (FractionRing A) (basisB.repr b 2)), ← mul_assoc,
    inv_mul_cancel₀ h3uvK_ne, one_mul]

lemma traceDual_mem_x2 :
    algebraMap B (FractionRing B) e2B / algebraMap A (FractionRing B) (3 * uA * vA) ∈
      Submodule.traceDual A (FractionRing A) (1 : Submodule B (FractionRing B)) := by
  have h3uvK_ne : algebraMap A (FractionRing A) (3 * uA * vA) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr three_uv_ne_zero
  have hdK_eq : algebraMap A (FractionRing B) (3 * uA * vA) =
      algebraMap (FractionRing A) (FractionRing B)
        (algebraMap A (FractionRing A) (3 * uA * vA)) :=
    IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B) _
  rw [Submodule.mem_traceDual]
  intro y hy
  rcases Submodule.mem_one.mp hy with ⟨b, rfl⟩
  rw [Algebra.traceForm_apply, basisB_expand b]
  have hdiv : ∀ z : FractionRing B,
      (algebraMap B (FractionRing B) e2B / algebraMap A (FractionRing B) (3 * uA * vA)) * z =
        (algebraMap A (FractionRing A) (3 * uA * vA))⁻¹ •
          (algebraMap B (FractionRing B) e2B * z) := by
    intro z
    rw [hdK_eq]
    simp only [div_eq_inv_mul, Algebra.smul_def, map_inv₀]
    ring
  rw [hdiv, map_smul, smul_eq_mul]
  simp only [map_add, mul_add, ← map_mul, mul_smul_comm, mul_one, e2B_mul_e1B, e2B_mul_e2B,
    trace_smul_K, trace_one_K, trace_e1B_K, trace_e2B_K, mul_zero, add_zero, zero_add]
  refine ⟨basisB.repr b 1, ?_⟩
  have h3uv_eq : algebraMap A (FractionRing A) (uA * vA) * 3 =
      algebraMap A (FractionRing A) (3 * uA * vA) := by
    simp only [map_mul, map_ofNat]; ring
  rw [h3uv_eq, mul_comm (algebraMap A (FractionRing A) (basisB.repr b 1)), ← mul_assoc,
    inv_mul_cancel₀ h3uvK_ne, one_mul]

lemma spanNorm_differentIdeal_le :
    Ideal.spanNorm A (differentIdeal A B) ≤
      Ideal.span ({uA ^ 3 * vA ^ 2, uA ^ 2 * vA ^ 3} : Set A) := by
  let J : Ideal A := Ideal.span ({uA ^ 3 * vA ^ 2, uA ^ 2 * vA ^ 3} : Set A)
  rw [Ideal.spanNorm, Ideal.map, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  rw [Algebra.intNorm_eq_norm]
  let a0 : A := basisB.repr b 0
  let a1 : A := basisB.repr b 1
  let a2 : A := basisB.repr b 2
  have hb_eq : b = a0 • (1 : B) + a1 • e1B + a2 • e2B := basisB_expand b
  let dK : FractionRing B := algebraMap A (FractionRing B) (3 * uA * vA)
  let x1 : FractionRing B := algebraMap B (FractionRing B) e1B / dK
  let x2 : FractionRing B := algebraMap B (FractionRing B) e2B / dK
  have hdiv_mem : algebraMap B (FractionRing B) b ∈
      (1 / Submodule.traceDual A (FractionRing A)
        (1 : Submodule B (FractionRing B)) : Submodule B (FractionRing B)) := hb
  rw [Submodule.mem_div_iff_forall_mul_mem] at hdiv_mem
  have hbx1 : algebraMap B (FractionRing B) b * x1 ∈
      (1 : Submodule B (FractionRing B)) := hdiv_mem x1 traceDual_mem_x1
  have hbx2 : algebraMap B (FractionRing B) b * x2 ∈
      (1 : Submodule B (FractionRing B)) := hdiv_mem x2 traceDual_mem_x2
  rcases Submodule.mem_one.mp hbx1 with ⟨w, hw⟩
  rcases Submodule.mem_one.mp hbx2 with ⟨z, hz⟩
  have h3uvK_ne : algebraMap A (FractionRing A) (3 * uA * vA) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr three_uv_ne_zero
  have hdK_ne : dK ≠ 0 := by
    rw [show dK = algebraMap (FractionRing A) (FractionRing B)
      (algebraMap A (FractionRing A) (3 * uA * vA)) from
      IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B) _]
    exact (map_ne_zero_iff _ (algebraMap (FractionRing A) (FractionRing B)).injective).mpr h3uvK_ne
  have hwB : b * e1B = (3 * uA * vA) • w := by
    apply IsFractionRing.injective B (FractionRing B)
    have h1 : algebraMap B (FractionRing B) b * (algebraMap B (FractionRing B) e1B / dK) =
        algebraMap B (FractionRing B) w := hw.symm
    have h2 : algebraMap B (FractionRing B) (b * e1B) =
        algebraMap B (FractionRing B) w * dK := by
      rw [map_mul, ← h1, mul_assoc, div_mul_cancel₀ _ hdK_ne]
    rw [h2, Algebra.smul_def, map_mul, mul_comm,
      ← IsScalarTower.algebraMap_apply A B (FractionRing B)]
  have hzB : b * e2B = (3 * uA * vA) • z := by
    apply IsFractionRing.injective B (FractionRing B)
    have h1 : algebraMap B (FractionRing B) b * (algebraMap B (FractionRing B) e2B / dK) =
        algebraMap B (FractionRing B) z := hz.symm
    have h2 : algebraMap B (FractionRing B) (b * e2B) =
        algebraMap B (FractionRing B) z * dK := by
      rw [map_mul, ← h1, mul_assoc, div_mul_cancel₀ _ hdK_ne]
    rw [h2, Algebra.smul_def, map_mul, mul_comm,
      ← IsScalarTower.algebraMap_apply A B (FractionRing B)]
  have hbe1 : b * e1B = (a2 * uA * vA) • (1 : B) + a0 • e1B + (a1 * uA) • e2B := by
    rw [hb_eq, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      one_mul, e1B_mul_e1B, e2B_mul_e1B, smul_smul, smul_smul]
    abel_nf
    simp [mul_assoc]
  have hbe2 : b * e2B = (a1 * uA * vA) • (1 : B) + (a2 * vA) • e1B + a0 • e2B := by
    rw [hb_eq, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      one_mul, e1B_mul_e2B, e2B_mul_e2B, smul_smul, smul_smul, mul_assoc a1 uA vA]
    abel
  have hrepr_comb : ∀ (r0 r1 r2 : A),
      basisB.repr (r0 • (1 : B) + r1 • e1B + r2 • e2B) 0 = r0 ∧
      basisB.repr (r0 • (1 : B) + r1 • e1B + r2 • e2B) 1 = r1 ∧
      basisB.repr (r0 • (1 : B) + r1 • e1B + r2 • e2B) 2 = r2 := by
    intro r0 r1 r2
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [← basisB_zero, ← basisB_one, ← basisB_two]
  have ha0_eq : a0 = 3 * uA * vA * basisB.repr w 1 := by
    have h1 := congrArg (fun t => basisB.repr t 1) (hbe1.symm.trans hwB)
    rw [(hrepr_comb _ _ _).2.1] at h1
    simpa [map_smul, Finsupp.smul_apply, smul_eq_mul] using h1
  have ha1_eq : a1 = 3 * vA * basisB.repr w 2 := by
    have h1 := congrArg (fun t => basisB.repr t 2) (hbe1.symm.trans hwB)
    rw [(hrepr_comb _ _ _).2.2] at h1
    have h2 : uA * a1 = uA * (3 * vA * basisB.repr w 2) := by
      simpa [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h1
    exact mul_left_cancel₀ uA_ne_zero h2
  have ha2_eq : a2 = 3 * uA * basisB.repr z 1 := by
    have h1 := congrArg (fun t => basisB.repr t 1) (hbe2.symm.trans hzB)
    rw [(hrepr_comb _ _ _).2.1] at h1
    have h2 : vA * a2 = vA * (3 * uA * basisB.repr z 1) := by
      simpa [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h1
    exact mul_left_cancel₀ vA_ne_zero h2
  have hnorm_eq : Algebra.norm A b =
      a0 ^ 3 + a1 ^ 3 * uA ^ 2 * vA + a2 ^ 3 * uA * vA ^ 2 - 3 * a0 * a1 * a2 * uA * vA := by
    rw [Algebra.norm_eq_matrix_det basisB, Matrix.det_fin_three]
    have hcol0 : ∀ i : Fin 3,
        Algebra.leftMulMatrix basisB b i 0 = basisB.repr b i := by
      intro i
      rw [Algebra.leftMulMatrix_eq_repr_mul, basisB_zero, mul_one]
    have hcol1 : ∀ i : Fin 3,
        Algebra.leftMulMatrix basisB b i 1 = basisB.repr (b * e1B) i := by
      intro i
      rw [Algebra.leftMulMatrix_eq_repr_mul, basisB_one]
    have hcol2 : ∀ i : Fin 3,
        Algebra.leftMulMatrix basisB b i 2 = basisB.repr (b * e2B) i := by
      intro i
      rw [Algebra.leftMulMatrix_eq_repr_mul, basisB_two]
    rw [hcol0, hcol0, hcol0, hcol1, hcol1, hcol1, hcol2, hcol2, hcol2, hbe1, hbe2,
      (hrepr_comb _ _ _).1, (hrepr_comb _ _ _).2.1, (hrepr_comb _ _ _).2.2,
      (hrepr_comb _ _ _).1, (hrepr_comb _ _ _).2.1, (hrepr_comb _ _ _).2.2]
    have hr0 : basisB.repr b 0 = a0 := rfl
    have hr1 : basisB.repr b 1 = a1 := rfl
    have hr2 : basisB.repr b 2 = a2 := rfl
    rw [hr0, hr1, hr2]
    ring
  rw [hnorm_eq, ha0_eq, ha1_eq, ha2_eq]
  let c0 := 3 * basisB.repr w 1
  let c1 := 3 * basisB.repr w 2
  let c2 := 3 * basisB.repr z 1
  have hfact :
      (3 * uA * vA * basisB.repr w 1) ^ 3 +
        (3 * vA * basisB.repr w 2) ^ 3 * uA ^ 2 * vA +
        (3 * uA * basisB.repr z 1) ^ 3 * uA * vA ^ 2 -
        3 * (3 * uA * vA * basisB.repr w 1) * (3 * vA * basisB.repr w 2) *
          (3 * uA * basisB.repr z 1) * uA * vA =
      (c0 ^ 3 * vA + c2 ^ 3 * uA - 3 * c0 * c1 * c2 * vA) * (uA ^ 3 * vA ^ 2) +
        (c1 ^ 3 * vA) * (uA ^ 2 * vA ^ 3) := by
    simp only [c0, c1, c2]; ring
  rw [hfact]
  refine Ideal.add_mem J ?_ ?_
  · exact Ideal.mul_mem_left J _ (Ideal.subset_span (by simp))
  · exact Ideal.mul_mem_left J _ (Ideal.subset_span (by simp))

lemma disproof_counterexample :
    Ideal.spanNorm A (differentIdeal A B) ≠ discriminantIdeal A B := by
  have hnot_mem : uA ^ 2 * vA ^ 2 ∉ Ideal.span ({uA ^ 3 * vA ^ 2, uA ^ 2 * vA ^ 3} : Set A) := by
    intro hmem
    rw [Ideal.mem_span_pair] at hmem
    rcases hmem with ⟨r, s, hrs⟩
    have hP := congrArg
      (fun a : A => coeff (Finsupp.single 0 2 + Finsupp.single 1 2) (eA.symm a)) hrs
    have heu : eA.symm uA = X0 := by rw [← eA_X0, eA.symm_apply_apply]
    have hev : eA.symm vA = X1 := by rw [← eA_X1, eA.symm_apply_apply]
    simp only [map_add, map_mul, map_pow, heu, hev] at hP
    have h1 : (X0 ^ 3 * X1 ^ 2 : P) =
        monomial (Finsupp.single 0 3 + Finsupp.single 1 2) (1 : ℂ) := by
      simp [monomial_fin2_eq]
    have h2 : (X0 ^ 2 * X1 ^ 3 : P) =
        monomial (Finsupp.single 0 2 + Finsupp.single 1 3) (1 : ℂ) := by
      simp [monomial_fin2_eq]
    have h3 : (X0 ^ 2 * X1 ^ 2 : P) =
        monomial (Finsupp.single 0 2 + Finsupp.single 1 2) (1 : ℂ) := by
      simp [monomial_fin2_eq]
    rw [h1, h2, h3, mul_comm (eA.symm r), mul_comm (eA.symm s), coeff_add, coeff_monomial_mul',
      coeff_monomial_mul', coeff_monomial, if_pos rfl] at hP
    have hn1 : ¬ ((Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 2 : Fin 2 →₀ ℕ) ≤
        Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := by
      intro hle
      have := hle 0
      simp at this
    have hn2 : ¬ ((Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 3 : Fin 2 →₀ ℕ) ≤
        Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2) := by
      intro hle
      have := hle 1
      simp at this
    simp only [hn1, hn2, ↓reduceIte, add_zero] at hP
    exact zero_ne_one hP
  intro heq
  exact hnot_mem (spanNorm_differentIdeal_le (heq.symm ▸ mem_discriminantIdeal_u2v2))

end TraceAndNorm

end Counterexample142591

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142591.main) := by
  intro h
  exact Counterexample142591.disproof_counterexample
    (h ℂ Counterexample142591.B Counterexample142591.isCohenMacaulay_B
      Counterexample142591.G Counterexample142591.card_G_ne_zero
      inferInstance
      ⟨Counterexample142591.t0, Counterexample142591.t0_mem_nonZeroDivisors,
        Counterexample142591.etale_away_t0⟩)
