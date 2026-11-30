import OMAStatements.S_mo_334834

open Polynomial
open scoped Quaternion

namespace Mo334834

abbrev H := ℍ[ℚ]
abbrev V := H × H

noncomputable def quartic (R : Type) [Ring R] : R[X] := X ^ 4 + C 4 * X ^ 2 + C 4 * X + C 2

noncomputable def cubic (R : Type) [Ring R] : R[X] := X ^ 3 + C 4 * X ^ 2 + C 2 * X - C 2

theorem quartic_degree (R : Type) [Ring R] [Nontrivial R] : (quartic R).natDegree = 4 := by
  apply le_antisymm
  · unfold quartic
    compute_degree
  · apply le_natDegree_of_ne_zero
    simp [quartic, coeff_X_pow, coeff_C_mul, coeff_mul_X]

theorem cubic_degree (R : Type) [Ring R] [Nontrivial R] : (cubic R).natDegree = 3 := by
  apply le_antisymm
  · unfold cubic
    compute_degree
  · apply le_natDegree_of_ne_zero
    simp [cubic, coeff_X_pow, coeff_C_mul, coeff_mul_X]

theorem quartic_monic (R : Type) [Ring R] [Nontrivial R] : (quartic R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 4 (quartic_degree R).le
  simp [quartic, coeff_X_pow, coeff_C_mul, coeff_mul_X]

theorem cubic_monic (R : Type) [Ring R] [Nontrivial R] : (cubic R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3 (cubic_degree R).le
  simp [cubic, coeff_X_pow, coeff_C_mul, coeff_mul_X]

theorem two_eisenstein {p : ℤ[X]} (hm : p.Monic) (hp : 0 < p.natDegree)
    (hmem : ∀ n < p.natDegree, (2 : ℤ) ∣ p.coeff n) (h0 : ¬ (4 : ℤ) ∣ p.coeff 0) :
    Irreducible (p.map (Int.castRingHom ℚ)) := by
  have hprime : (Ideal.span ({2} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  have hE : p.IsEisensteinAt (Ideal.span ({2} : Set ℤ)) := by
    apply hm.isEisensteinAt_of_mem_of_notMem hprime.ne_top
    · intro n hn
      exact Ideal.mem_span_singleton.mpr (hmem n hn)
    · simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h0
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (hE.irreducible hprime hm.isPrimitive hp)

theorem quartic_irred : Irreducible (quartic ℚ) := by
  have h := two_eisenstein (quartic_monic ℤ) (by rw [quartic_degree]; decide)
    (by
      intro n hn
      rw [quartic_degree] at hn
      interval_cases n <;> norm_num [quartic, coeff_X_pow, coeff_C_mul, coeff_mul_X, coeff_X])
    (by norm_num [quartic, coeff_X_pow, coeff_C_mul])
  simpa [quartic, map_ofNat] using h

theorem cubic_irred : Irreducible (cubic ℚ) := by
  have h := two_eisenstein (cubic_monic ℤ) (by rw [cubic_degree]; decide)
    (by
      intro n hn
      rw [cubic_degree] at hn
      interval_cases n <;> norm_num [cubic, coeff_X_pow, coeff_C_mul, coeff_mul_X])
    (by norm_num [cubic, coeff_X_pow, coeff_C_mul])
  simpa [cubic, map_ofNat] using h

theorem quat_small (a : H) : (minpoly ℚ a).natDegree ≤ 2 := by
  let p : ℚ[X] := X ^ 2 + C (-2 * a.re) * X + C (Quaternion.normSq a)
  have hp : p.natDegree ≤ 2 := by
    dsimp [p]
    compute_degree
  have hm : p.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one 2 hp
    simp [p, coeff_X_pow, coeff_mul_X]
  have hz : aeval a p = 0 := by
    simp only [p, aeval_add, aeval_mul, map_pow, aeval_X, aeval_C]
    change a ^ 2 + ((-2 * a.re : ℚ) : H) * a + ((Quaternion.normSq a : ℚ) : H) = 0
    ext <;>
      simp [pow_two, Quaternion.normSq_def', Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ a hz) hm.ne_zero).trans hp

theorem quat_no_root (a : H) {p : ℚ[X]} (hm : p.Monic) (hi : Irreducible p)
    (hd : 2 < p.natDegree) : aeval a p ≠ 0 := by
  intro h
  rw [minpoly.eq_of_irreducible_of_monic hi h hm] at hd
  exact (not_lt_of_ge (quat_small a)) hd

theorem quat_center (a : H) (h : a ∈ Subring.center H) : a = (a.re : H) := by
  let i : H := QuaternionAlgebra.mk 0 1 0 0
  let j : H := QuaternionAlgebra.mk 0 0 1 0
  have hi := Subring.mem_center_iff.mp h i
  have hj := Subring.mem_center_iff.mp h j
  have hI := congrArg (fun x : H => x.imK) hj
  have hJ := congrArg (fun x : H => x.imK) hi
  have hK := congrArg (fun x : H => x.imJ) hi
  simp only [Quaternion.imK_mul, Quaternion.imJ_mul] at hI hJ hK
  change 0 * a.imK + 0 * a.imJ - 1 * a.imI + 0 * a.re =
    a.re * 0 + a.imI * 1 - a.imJ * 0 + a.imK * 0 at hI
  change 0 * a.imK + 1 * a.imJ - 0 * a.imI + 0 * a.re =
    a.re * 0 + a.imI * 0 - a.imJ * 1 + a.imK * 0 at hJ
  change 0 * a.imJ - 1 * a.imK + 0 * a.re + 0 * a.imI =
    a.re * 0 - a.imI * 0 + a.imJ * 0 + a.imK * 1 at hK
  apply Quaternion.ext <;> simp <;> linarith

def u : H := QuaternionAlgebra.mk 0 1 1 0
def v : H := QuaternionAlgebra.mk 0 2 0 0

-- The coefficients act on the right because V is a left H-module.
def T : Module.End H V where
  toFun x := (x.2, -(x.1 * u) - x.2 * v)
  map_add' x y := by ext <;> simp [add_mul] <;> abel
  map_smul' c x := by
    change (c * x.2, -((c * x.1) * u) - (c * x.2) * v) =
      (c * x.2, c * (-(x.1 * u) - x.2 * v))
    simp [mul_sub, mul_neg, mul_assoc]

theorem end_quartic_eq {R A : Type} [CommRing R] [Ring A] [Algebra R A] (a : A) :
    aeval a (quartic R) = a ^ 4 + (4 : A) * a ^ 2 + (4 : A) * a + 2 := by
  simp [quartic, map_ofNat]

theorem recurrence (a b c d e : H)
    (hc : c = -(a * u) - b * v) (hd : d = -(b * u) - c * v)
    (he : e = -(c * u) - d * v) : e + 4 * c + 4 * b + 2 * a = 0 := by
  have hu : u * u = -2 := by
    apply Quaternion.ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
    · change (0 * 0 - 1 * 1 - 1 * 1 - 0 * 0 : ℚ) = -2
      norm_num
    · change (0 * 1 + 1 * 0 + 1 * 0 - 0 * 1 : ℚ) = 0
      norm_num
    · change (0 * 1 - 1 * 0 + 1 * 0 + 0 * 1 : ℚ) = 0
      norm_num
    · change (0 * 0 + 1 * 1 - 1 * 1 + 0 * 0 : ℚ) = 0
      norm_num
  have hv : v * v = -4 := by
    apply Quaternion.ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
    · change (0 * 0 - 2 * 2 - 0 * 0 - 0 * 0 : ℚ) = -4
      norm_num
    · change (0 * 2 + 2 * 0 + 0 * 0 - 0 * 0 : ℚ) = 0
      norm_num
    · change (0 * 0 - 2 * 0 + 0 * 0 + 0 * 2 : ℚ) = 0
      norm_num
    · change (0 * 0 + 2 * 0 - 0 * 2 + 0 * 0 : ℚ) = 0
      norm_num
  have huv : v * u + u * v = -4 := by
    apply Quaternion.ext
    · change (v * u).re + (u * v).re = -4
      rw [Quaternion.re_mul, Quaternion.re_mul]
      change (0 * 0 - 2 * 1 - 0 * 1 - 0 * 0) + (0 * 0 - 1 * 2 - 1 * 0 - 0 * 0 : ℚ) = -4
      norm_num
    · change (v * u).imI + (u * v).imI = 0
      rw [Quaternion.imI_mul, Quaternion.imI_mul]
      change (0 * 1 + 2 * 0 + 0 * 0 - 0 * 1) + (0 * 2 + 1 * 0 + 1 * 0 - 0 * 0 : ℚ) = 0
      norm_num
    · change (v * u).imJ + (u * v).imJ = 0
      rw [Quaternion.imJ_mul, Quaternion.imJ_mul]
      change (0 * 1 - 2 * 0 + 0 * 0 + 0 * 1) + (0 * 0 - 1 * 0 + 1 * 0 + 0 * 2 : ℚ) = 0
      norm_num
    · change (v * u).imK + (u * v).imK = 0
      rw [Quaternion.imK_mul, Quaternion.imK_mul]
      change (0 * 0 + 2 * 1 - 0 * 1 + 0 * 0) + (0 * 0 + 1 * 0 - 1 * 2 + 0 * 0 : ℚ) = 0
      norm_num
  calc
    _ = -(c * u) + b * (u * v) + c * (v * v) + 4 * c + 4 * b + 2 * a := by
      rw [he, hd]
      noncomm_ring
    _ = -(c * u) + b * (u * v) + 4 * b + 2 * a := by
      rw [hv]
      noncomm_ring
    _ = b * (v * u + u * v) + a * (u * u) + 4 * b + 2 * a := by
      rw [hc]
      noncomm_ring
    _ = 0 := by
      rw [hu, huv]
      noncomm_ring

theorem T_root : aeval T (quartic ℚ) = 0 := by
  rw [end_quartic_eq]
  apply LinearMap.ext
  intro x
  change T (T (T (T x))) + (4 : ℕ) • T (T x) + (4 : ℕ) • T x + (2 : ℕ) • x = 0
  simp only [nsmul_eq_mul]
  let a := x.1
  let b := x.2
  let c := -(a * u) - b * v
  let d := -(b * u) - c * v
  let e := -(c * u) - d * v
  let f := -(d * u) - e * v
  change (e + 4 * c + 4 * b + 2 * a, f + 4 * d + 4 * c + 2 * b) = (0, 0)
  exact Prod.ext (recurrence a b c d e rfl rfl rfl) (recurrence b c d e f rfl rfl rfl)

theorem quadratic_shape {F : Type} [Field F] {p : F[X]} (hm : p.Monic)
    (hp : p.natDegree = 2) : p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  have h2 : p.coeff 2 = 1 := hp ▸ hm.coeff_natDegree
  apply Polynomial.ext
  intro n
  by_cases hn : n < 3
  · interval_cases n <;> simp [coeff_X_pow, coeff_mul_X, coeff_X, h2]
  · have hlt : p.natDegree < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2' : n ≠ 2 := by omega
    simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, h0, h2', Ne.symm h1]

theorem quartic_no_quad_factor (L : Type) [Field L]
    (hRing : L →+* H)
    (p q : L[X]) (hp : p.Monic) (hq : q.Monic)
    (hp2 : p.natDegree = 2) (hq2 : q.natDegree = 2)
    (he : quartic L = p * q) : False := by
  let a := p.coeff 1
  let b := p.coeff 0
  let d := q.coeff 1
  let e := q.coeff 0
  have hh : quartic L = (X ^ 2 + C a * X + C b) * (X ^ 2 + C d * X + C e) := by
    calc
      quartic L = p * q := he
      _ = _ := congrArg₂ (· * ·) (quadratic_shape hp hp2) (quadratic_shape hq hq2)
  have hprod : (X ^ 2 + C a * X + C b) * (X ^ 2 + C d * X + C e) =
      X ^ 4 + C (a + d) * X ^ 3 + C (b + e + a * d) * X ^ 2 +
        C (a * e + b * d) * X + C (b * e) := by
    simp only [map_add, map_mul]
    ring
  rw [hprod] at hh
  have h3 : (0 : L) = a + d := by
    simpa [quartic, coeff_X_pow, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X, coeff_X] using
      congrArg (fun p : L[X] => p.coeff 3) hh
  have h2 : (4 : L) = b + e + a * d := by
    simpa [quartic, coeff_X_pow, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X, coeff_X] using
      congrArg (fun p : L[X] => p.coeff 2) hh
  have h1 : (4 : L) = a * e + b * d := by
    simpa [quartic, coeff_X_pow, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X, coeff_X] using
      congrArg (fun p : L[X] => p.coeff 1) hh
  have h0 : (2 : L) = b * e := by
    simpa [quartic, coeff_X_pow, coeff_C_mul, coeff_mul_X, coeff_X] using
      congrArg (fun p : L[X] => p.coeff 0) hh
  -- Eliminating the two constant coefficients gives the cubic in a squared over two.
  have hsum : b + e = a ^ 2 + 4 := by linear_combination -h2 + a * h3
  have hdiff : a * (e - b) = 4 := by linear_combination -h1 + b * h3
  have heq : a ^ 2 * ((a ^ 2 + 4) ^ 2 - 8) = 16 := by
    calc
      _ = a ^ 2 * ((b + e) ^ 2 - 4 * (b * e)) := by rw [hsum, ← h0]; ring
      _ = (a * (e - b)) ^ 2 := by ring
      _ = 16 := by rw [hdiff]; norm_num
  let t := a ^ 2 / 2
  have htwo : (2 : L) ≠ 0 := by
    intro ht
    have hh : (2 : H) = 0 := by simpa only [map_ofNat, map_zero] using congrArg hRing ht
    have hr := congrArg (fun x : H => x.re) hh
    change (2 : ℚ) = 0 at hr
    norm_num at hr
  have ht : t ^ 3 + 4 * t ^ 2 + 2 * t - 2 = 0 := by
    dsimp [t]
    field_simp
    linear_combination heq
  have hz := congrArg hRing ht
  simp only [map_add, map_mul, map_pow, map_sub, map_zero, map_ofNat] at hz
  apply quat_no_root (hRing t) (cubic_monic ℚ) cubic_irred (by rw [cubic_degree]; decide)
  simpa [cubic, map_ofNat] using hz

theorem quartic_no_root_subfield (L : Type) [Field L] (ι : L →+* H)
    (a : L) : (quartic L).eval a ≠ 0 := by
  intro h
  simp [quartic, map_ofNat] at h
  have hz := congrArg ι h
  simp only [map_add, map_mul, map_pow, map_zero, map_ofNat] at hz
  exact quat_no_root (ι a) (quartic_monic ℚ) quartic_irred (by rw [quartic_degree]; decide)
    (by rw [end_quartic_eq]; exact hz)

theorem quartic_no_two_end (L : Type) [Field L] (ι : L →+* H)
    (B : Module.End L (Fin 2 → L)) (hB : aeval B (quartic L) = 0) : False := by
  have hI : IsIntegral L B := ⟨quartic L, quartic_monic L, hB⟩
  let p := minpoly L B
  have hp : p.Monic := minpoly.monic hI
  have hp0 : 0 < p.natDegree := minpoly.natDegree_pos hI
  have hp2' : p.natDegree ≤ 2 := by
    have hdiv := minpoly.dvd L B (LinearMap.aeval_self_charpoly B)
    have h := natDegree_le_of_dvd hdiv (LinearMap.charpoly_monic B).ne_zero
    simpa [LinearMap.charpoly_natDegree, Module.finrank_pi] using h
  obtain ⟨q, hq⟩ := minpoly.dvd L B hB
  change quartic L = p * q at hq
  have hq' : q.Monic := hp.of_mul_monic_left (hq ▸ quartic_monic L)
  have hpne : p.natDegree ≠ 1 := by
    intro h1
    have he : (quartic L).eval (-p.coeff 0) = 0 := by
      rw [hq, eval_mul, hp.eq_X_add_C h1]
      simp
    exact quartic_no_root_subfield L ι _ he
  have hp2 : p.natDegree = 2 := by omega
  have hdeg := congrArg natDegree hq
  rw [quartic_degree, natDegree_mul hp.ne_zero hq'.ne_zero, hp2] at hdeg
  exact quartic_no_quad_factor L ι p q hp hq' hp2 (by omega) hq

theorem lift_annihilator (L : Type) [Field L] (B : Module.End L (Fin 2 → L))
    (inc : (Fin 2 → L) →+ V) (hinj : Function.Injective inc)
    (hcomm : ∀ x, inc (B x) = T (inc x)) : aeval B (quartic L) = 0 := by
  have hpow (n : ℕ) (x : Fin 2 → L) : inc ((B ^ n) x) = (T ^ n) (inc x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply, hcomm, ih]
  apply LinearMap.ext
  intro x
  apply hinj
  rw [LinearMap.zero_apply, map_zero, end_quartic_eq]
  change inc ((B ^ 4) x + (4 : ℕ) • (B ^ 2) x + (4 : ℕ) • B x + (2 : ℕ) • x) = 0
  simp only [map_add, map_nsmul, hpow, hcomm]
  have hTx := LinearMap.congr_fun T_root (inc x)
  rw [end_quartic_eq] at hTx
  exact hTx

noncomputable def coordinates (L : Type) [Field L] (ι : L →+* H)
    (b : Module.Basis (Fin 2) H V) : (Fin 2 → L) →+ V :=
  b.equivFun.symm.toLinearMap.toAddMonoidHom.comp
    { toFun := fun x i => ι (x i)
      map_zero' := funext fun _ => map_zero ι
      map_add' := fun x y => funext fun i => map_add ι (x i) (y i) }

theorem coordinates_apply (L : Type) [Field L] (ι : L →+* H)
    (b : Module.Basis (Fin 2) H V) (x : Fin 2 → L) :
    coordinates L ι b x = ∑ i, ι (x i) • b i :=
  b.equivFun_symm_apply (fun i => ι (x i))

theorem coordinates_inj (L : Type) [Field L] (ι : L →+* H)
    (b : Module.Basis (Fin 2) H V) : Function.Injective (coordinates L ι b) := by
  intro x y h
  have he : (fun i : Fin 2 => ι (x i)) = (fun i : Fin 2 => ι (y i)) :=
    b.equivFun.symm.injective h
  exact funext fun i => ι.injective (congrFun he i)

theorem no_descent_basis (L : Type) [Field L] (ι : L →+* H)
    (b : Module.Basis (Fin 2) H V) (d : Fin 2 → Fin 2 → L)
    (ht : ∀ j, T (b j) = ∑ i, ι (d j i) • b i) : False := by
  let B : Module.End L (Fin 2 → L) := Matrix.toLin' (fun i j => d j i)
  have hb (x : Fin 2 → L) (i : Fin 2) : B x i = ∑ j, x j * d j i := by
    change (∑ j, d j i * x j) = _
    simp only [mul_comm]
  have hcomm (x : Fin 2 → L) : coordinates L ι b (B x) = T (coordinates L ι b x) := by
    simp only [coordinates_apply, hb, map_sum, map_mul, Finset.sum_smul, map_smul, ht,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  exact quartic_no_two_end L ι B
    (lift_annihilator L B (coordinates L ι b) (coordinates_inj L ι b) hcomm)

theorem no_descent (L : Subfield H)
    (hL : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a)
    (n : ℕ) (b : Module.Basis (Fin n) H V)
    (hc : ∀ i : Fin n, ∃ c : Fin n → H, (∀ j, c j ∈ L) ∧
      T (b i) = ∑ j, c j • b j) : False := by
  classical
  have hn := Module.finrank_eq_card_basis b
  rw [Module.finrank_prod, Module.finrank_self, Fintype.card_fin] at hn
  have hn' : n = 2 := by omega
  subst n
  letI : Field L :=
    { (inferInstance : DivisionRing L) with
      mul_comm := fun a b => Subtype.ext (hL a a.property b b.property) }
  choose c hmem hT using hc
  exact no_descent_basis L L.subtype b (fun i j => ⟨c i j, hmem i j⟩) hT

end Mo334834

open Mo334834 OMA.S_mo_334834

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334834.main) := by
  intro h
  letI : Fact (Irreducible (quartic ℚ)) := ⟨quartic_irred⟩
  let f : AdjoinRoot (quartic ℚ) →+* Module.End H V :=
    Ideal.Quotient.lift _ (aeval T).toRingHom (by
      intro g hg
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
      simp [T_root])
  have hf (p : ℚ[X]) : f (AdjoinRoot.mk (quartic ℚ) p) = aeval T p := rfl
  let E := f.range
  have hE : IsCentralSubfield E := by
    refine ⟨?_, one_ne_zero, ?_, ?_⟩
    · intro a ha
      refine ⟨f (AdjoinRoot.mk (quartic ℚ) (C a.re)), ⟨_, rfl⟩, ?_⟩
      intro x
      rw [hf, aeval_C]
      change a.re • x = a • x
      conv_rhs => rw [quat_center a ha]
      apply Prod.ext <;> exact (Quaternion.coe_mul_eq_smul _ _).symm
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      change f a * f b = f b * f a
      rw [← map_mul, ← map_mul, mul_comm a b]
    · rintro _ ⟨a, rfl⟩ ha
      have ha' : a ≠ 0 := fun hz => ha (by simp [hz])
      refine ⟨f a⁻¹, ⟨_, rfl⟩, ?_⟩
      change f a * f a⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ ha', map_one]
  have hT : T ∈ E := ⟨AdjoinRoot.root (quartic ℚ), by rw [AdjoinRoot.root, hf, aeval_X]⟩
  obtain ⟨L, hL, n, b, hb⟩ := h H V E hE
  exact no_descent L hL.2 n b (hb T hT)
