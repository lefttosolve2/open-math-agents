import OMAReductions.R_oeis_a330221_R1

/-!
# Proof of `oeis-a330221.R1.H1`

Let `K` be an imaginary quadratic number field (`Module.finrank ℚ K = 2`, `D = NumberField.discr K < 0`),
and let `p` be a prime satisfying `Splits D p`.

1. Using a `ℤ`-basis `b₀` of `𝓞 K` and `Int.gcd` / Bézout's identity on the coordinates of `1 : 𝓞 K`,
   we construct an integral basis `b : Basis (Fin 2) ℤ (𝓞 K)` with `b 0 = 1` and `b 1 = ω`.
2. From the characteristic polynomial of left multiplication by `ω`, we get `ω^2 = t * ω - m`
   and `D = t^2 - 4 * m`, where `t = Algebra.trace ℤ (𝓞 K) ω` and `m = Algebra.norm ℤ ω`.
3. The hypothesis `Splits D p` produces two distinct roots `r₁ ≠ r₂` in `ZMod p` of `X^2 - t * X + m = 0`.
4. These yield two surjective ring homomorphisms `φ₁, φ₂ : 𝓞 K →+* ZMod p` with `φᵢ ω = rᵢ`.
5. Setting `P = RingHom.ker φ₁`, we obtain that `P` is maximal (hence prime), `P.absNorm = p`, and
   for `y = ω - (r₁.val : 𝓞 K) ∈ P`, `y^2 ∈ P^2` satisfies `φ₂ (y^2) = (r₂ - r₁)^2 ≠ 0`, so
   `y^2 ∉ Ideal.span {(p : 𝓞 K)}`, hence `¬ P^2 ≤ Ideal.span {(p : 𝓞 K)}`.
-/

open scoped Matrix NumberField
open Module

namespace OMA.P_oeis_a330221_R1_H1

open OMA.S_oeis_a330221

private lemma trace_sq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 2).trace = A.trace ^ 2 - 2 * A.det := by
  simp [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.det_fin_two]
  ring

private lemma discr_one_element {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (b : Basis (Fin 2) R S) (x : S) :
    Algebra.discr R (![1, x] : Fin 2 → S) =
      (Algebra.trace R S x) ^ 2 - 4 * Algebra.norm R x := by
  have hone : Algebra.trace R S 1 = 2 := by
    simpa [two_nsmul] using Algebra.trace_algebraMap_of_basis b (1 : R)
  have htrace : Algebra.trace R S (x * x) =
      (Algebra.trace R S x) ^ 2 - 2 * Algebra.norm R x := by
    simp only [Algebra.trace_eq_matrix_trace b, Algebra.norm_eq_matrix_det b, map_mul]
    simpa only [pow_two] using trace_sq (Algebra.leftMulMatrix b x)
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hone, htrace]
  ring

private lemma quadratic_relation {S : Type*} [CommRing S] (b : Basis (Fin 2) ℤ S) (x : S) :
    x ^ 2 = (Algebra.trace ℤ S x : S) * x - (Algebra.norm ℤ x : S) := by
  let _ : Module.Free ℤ S := Module.Free.of_basis b
  let _ : Module.Finite ℤ S := Module.Finite.of_basis b
  have h := Algebra.aeval_self_charpoly_lmul (R := ℤ) x
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℤ S x) b, ← Algebra.leftMulMatrix_apply b,
    Matrix.charpoly_fin_two, ← Algebra.trace_eq_matrix_trace b, ← Algebra.norm_eq_matrix_det b] at h
  have h' : x ^ 2 - (Algebra.trace ℤ S x : S) * x + (Algebra.norm ℤ x : S) = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      eq_intCast (algebraMap ℤ S)] using h
  linear_combination h'

/-- Every quadratic ring of integers has a `ℤ`-basis `{1, ω}`. -/
private lemma exists_basis_one_omega (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ (ω : 𝓞 K) (b : Basis (Fin 2) ℤ (𝓞 K)), b 0 = 1 ∧ b 1 = ω := by
  classical
  let b_raw := NumberField.RingOfIntegers.basis K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_basis b_raw, NumberField.RingOfIntegers.rank, hdeg]
  let b₀ : Basis (Fin 2) ℤ (𝓞 K) := b_raw.reindex (Fintype.equivFinOfCardEq hcard)
  let a : ℤ := b₀.repr 1 0
  let c : ℤ := b₀.repr 1 1
  have h1_eq : (1 : 𝓞 K) = a • b₀ 0 + c • b₀ 1 := by
    have h := (b₀.sum_repr (1 : 𝓞 K)).symm
    simpa [Fin.sum_univ_two, a, c] using h
  have hgcd : Int.gcd a c = 1 := by
    let g : ℕ := Int.gcd a c
    obtain ⟨a', ha'⟩ : (g : ℤ) ∣ a := Int.gcd_dvd_left a c
    obtain ⟨c', hc'⟩ : (g : ℤ) ∣ c := Int.gcd_dvd_right a c
    let z : 𝓞 K := a' • b₀ 0 + c' • b₀ 1
    have hgz : ((g : ℤ) : 𝓞 K) * z = 1 := by
      calc ((g : ℤ) : 𝓞 K) * z
          = (g : ℤ) • z := by rw [zsmul_eq_mul]
        _ = ((g : ℤ) * a') • b₀ 0 + ((g : ℤ) * c') • b₀ 1 := by
              simp only [z, smul_add, mul_smul]
        _ = a • b₀ 0 + c • b₀ 1 := by rw [← ha', ← hc']
        _ = 1 := h1_eq.symm
    have hnorm := congrArg (Algebra.norm ℤ) hgz
    rw [map_mul, map_one] at hnorm
    have hng : Algebra.norm ℤ ((g : ℤ) : 𝓞 K) = (g : ℤ) ^ 2 := by
      simpa using Algebra.norm_algebraMap_of_basis b₀ (g : ℤ)
    rw [hng] at hnorm
    have habs := congrArg Int.natAbs hnorm
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_one] at habs
    have hg1 : g ^ 2 = 1 := Nat.eq_one_of_mul_eq_one_right habs
    nlinarith
  let u : ℤ := Int.gcdA a c
  let v : ℤ := Int.gcdB a c
  have hbez : a * u + c * v = 1 := by
    have h := Int.gcd_eq_gcd_ab a c
    rw [hgcd] at h
    exact h.symm
  let ω : 𝓞 K := (-v) • b₀ 0 + u • b₀ 1
  let e : 𝓞 K ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun x => ![u * b₀.repr x 0 + v * b₀.repr x 1, -c * b₀.repr x 0 + a * b₀.repr x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [map_add] <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;>
          (simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply];
           dsimp; ring)
      invFun := fun f => f 0 • (1 : 𝓞 K) + f 1 • ω
      left_inv := fun x => by
        have hx : x = b₀.repr x 0 • b₀ 0 + b₀.repr x 1 • b₀ 1 := by
          simpa [Fin.sum_univ_two] using (b₀.sum_repr x).symm
        calc (u * b₀.repr x 0 + v * b₀.repr x 1) • (1 : 𝓞 K) +
              (-c * b₀.repr x 0 + a * b₀.repr x 1) • ω
            = (u * b₀.repr x 0 + v * b₀.repr x 1) • (a • b₀ 0 + c • b₀ 1) +
              (-c * b₀.repr x 0 + a * b₀.repr x 1) • ((-v) • b₀ 0 + u • b₀ 1) := by
                rw [h1_eq]
          _ = ((a * u + c * v) * b₀.repr x 0) • b₀ 0 +
              ((a * u + c * v) * b₀.repr x 1) • b₀ 1 := by
                simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_neg]
                ring
          _ = b₀.repr x 0 • b₀ 0 + b₀.repr x 1 • b₀ 1 := by rw [hbez, one_mul, one_mul]
          _ = x := hx.symm
      right_inv := fun f => by
        have hr0 : b₀.repr (f 0 • (1 : 𝓞 K) + f 1 • ω) 0 = f 0 * a + f 1 * (-v) := by
          simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, ω, Basis.repr_self, a]
          simp
        have hr1 : b₀.repr (f 0 • (1 : 𝓞 K) + f 1 • ω) 1 = f 0 * c + f 1 * u := by
          simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, ω, Basis.repr_self, c]
          simp
        ext i; fin_cases i
        · change u * b₀.repr (f 0 • (1 : 𝓞 K) + f 1 • ω) 0 +
              v * b₀.repr (f 0 • (1 : 𝓞 K) + f 1 • ω) 1 = f 0
          rw [hr0, hr1]; linear_combination f 0 * hbez
        · change -c * b₀.repr (f 0 • (1 : 𝓞 K) + f 1 • ω) 0 +
              a * b₀.repr (f 0 • (1 : 𝓞 K) + f 1 • ω) 1 = f 1
          rw [hr0, hr1]; linear_combination f 1 * hbez }
  let b : Basis (Fin 2) ℤ (𝓞 K) := Basis.ofEquivFun e
  refine ⟨ω, b, ?_, ?_⟩
  · apply b.repr.injective
    ext i
    rw [Basis.repr_self, Basis.ofEquivFun_repr_apply]
    fin_cases i
    · change (Finsupp.single (0 : Fin 2) (1 : ℤ)) 0 = u * a + v * c
      rw [Finsupp.single_eq_same]; linarith
    · change (Finsupp.single (0 : Fin 2) (1 : ℤ)) 1 = -c * a + a * c
      rw [Finsupp.single_eq_of_ne (by decide)]; ring
  · apply b.repr.injective
    ext i
    rw [Basis.repr_self, Basis.ofEquivFun_repr_apply]
    have hω0 : b₀.repr ω 0 = -v := by
      simp only [ω, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Basis.repr_self]
      simp
    have hω1 : b₀.repr ω 1 = u := by
      simp only [ω, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Basis.repr_self]
      simp
    fin_cases i
    · change (Finsupp.single (1 : Fin 2) (1 : ℤ)) 0 = u * b₀.repr ω 0 + v * b₀.repr ω 1
      rw [Finsupp.single_eq_of_ne (by decide), hω0, hω1]; ring
    · change (Finsupp.single (1 : Fin 2) (1 : ℤ)) 1 = -c * b₀.repr ω 0 + a * b₀.repr ω 1
      rw [Finsupp.single_eq_same, hω0, hω1]; linarith

/-- Build a surjective ring homomorphism `𝓞 K →+* ZMod p` sending `ω ↦ r` for a root `r` of
`X^2 - t X + m = 0` in `ZMod p`. -/
private noncomputable def mkModHom {K : Type} [Field K] [NumberField K]
    (ω : 𝓞 K) (b : Basis (Fin 2) ℤ (𝓞 K)) (hb0 : b 0 = 1) (hb1 : b 1 = ω)
    (t m : ℤ) (hquad : ω ^ 2 = (t : 𝓞 K) * ω - (m : 𝓞 K))
    (p : ℕ) (r : ZMod p) (hr : r ^ 2 = (t : ZMod p) * r - (m : ZMod p)) :
    𝓞 K →+* ZMod p where
  toFun z := (b.repr z 0 : ZMod p) + (b.repr z 1 : ZMod p) * r
  map_one' := by
    have h0 : b.repr 1 0 = 1 := by rw [← hb0, Basis.repr_self]; simp
    have h1 : b.repr 1 1 = 0 := by rw [← hb0, Basis.repr_self]; simp
    simp [h0, h1]
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, Int.cast_add]
    ring
  map_mul' x y := by
    let x₀ : ℤ := b.repr x 0
    let x₁ : ℤ := b.repr x 1
    let y₀ : ℤ := b.repr y 0
    let y₁ : ℤ := b.repr y 1
    have hx : x = (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * ω := by
      have h := (b.sum_repr x).symm
      simpa [Fin.sum_univ_two, hb0, hb1, zsmul_eq_mul, x₀, x₁] using h
    have hy : y = (y₀ : 𝓞 K) + (y₁ : 𝓞 K) * ω := by
      have h := (b.sum_repr y).symm
      simpa [Fin.sum_univ_two, hb0, hb1, zsmul_eq_mul, y₀, y₁] using h
    have hxy : x * y = (x₀ * y₀ - x₁ * y₁ * m) • b 0 +
        (x₀ * y₁ + x₁ * y₀ + x₁ * y₁ * t) • b 1 := by
      rw [hx, hy, hb0, hb1]
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, mul_one]
      linear_combination (x₁ : 𝓞 K) * (y₁ : 𝓞 K) * hquad
    have hr0 : b.repr (x * y) 0 = x₀ * y₀ - x₁ * y₁ * m := by
      rw [hxy, map_add, map_smul, map_smul]
      simp [Basis.repr_self]
    have hr1 : b.repr (x * y) 1 = x₀ * y₁ + x₁ * y₀ + x₁ * y₁ * t := by
      rw [hxy, map_add, map_smul, map_smul]
      simp [Basis.repr_self]
    change (b.repr (x * y) 0 : ZMod p) + (b.repr (x * y) 1 : ZMod p) * r =
      ((x₀ : ZMod p) + (x₁ : ZMod p) * r) * ((y₀ : ZMod p) + (y₁ : ZMod p) * r)
    rw [hr0, hr1]
    push_cast
    linear_combination -(x₁ : ZMod p) * (y₁ : ZMod p) * hr

private lemma mkModHom_omega {K : Type} [Field K] [NumberField K]
    (ω : 𝓞 K) (b : Basis (Fin 2) ℤ (𝓞 K)) (hb0 : b 0 = 1) (hb1 : b 1 = ω)
    (t m : ℤ) (hquad : ω ^ 2 = (t : 𝓞 K) * ω - (m : 𝓞 K))
    (p : ℕ) (r : ZMod p) (hr : r ^ 2 = (t : ZMod p) * r - (m : ZMod p)) :
    mkModHom ω b hb0 hb1 t m hquad p r hr ω = r := by
  change (b.repr ω 0 : ZMod p) + (b.repr ω 1 : ZMod p) * r = r
  have h0 : b.repr ω 0 = 0 := by rw [← hb1, Basis.repr_self]; simp
  have h1 : b.repr ω 1 = 1 := by rw [← hb1, Basis.repr_self]; simp
  simp [h0, h1]

private lemma mkModHom_surjective {K : Type} [Field K] [NumberField K]
    (ω : 𝓞 K) (b : Basis (Fin 2) ℤ (𝓞 K)) (hb0 : b 0 = 1) (hb1 : b 1 = ω)
    (t m : ℤ) (hquad : ω ^ 2 = (t : 𝓞 K) * ω - (m : 𝓞 K))
    (p : ℕ) [NeZero p] (r : ZMod p) (hr : r ^ 2 = (t : ZMod p) * r - (m : ZMod p)) :
    Function.Surjective (mkModHom ω b hb0 hb1 t m hquad p r hr) := by
  intro u
  refine ⟨(u.val : 𝓞 K), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

private lemma exists_distinct_roots {p : ℕ} (hp : p.Prime) (t m : ℤ)
    (hsplit : Splits (t ^ 2 - 4 * m) p) :
    ∃ r₁ r₂ : ZMod p, r₁ ≠ r₂ ∧
      r₁ ^ 2 = (t : ZMod p) * r₁ - (m : ZMod p) ∧
      r₂ ^ 2 = (t : ZMod p) * r₂ - (m : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    unfold Splits at hsplit
    simp only [↓reduceIte] at hsplit
    have ht_odd : t % 2 = 1 := by
      rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hsq : (k + k) ^ 2 - 4 * m = 4 * (k ^ 2 - m) := by ring
        rw [hsq] at hsplit; omega
      · omega
    have hm_even : m % 2 = 0 := by
      have htsq : t ^ 2 % 8 = 1 := by
        obtain ⟨q, hq⟩ : ∃ q, t = 2 * q + 1 := ⟨t / 2, by omega⟩
        have hq' : t ^ 2 = 4 * q * (q + 1) + 1 := by rw [hq]; ring
        have hev : 2 ∣ q * (q + 1) := by
          rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (k + k + 1), by ring⟩
          · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
        obtain ⟨k, hk⟩ := hev
        have : t ^ 2 = 8 * k + 1 := by linarith
        omega
      omega
    have ht2 : (t : ZMod 2) = 1 := by
      rw [← Int.emod_add_mul_ediv t 2, ht_odd]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2]; ring
    have hm2 : (m : ZMod 2) = 0 := by
      rw [← Int.emod_add_mul_ediv m 2, hm_even]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2]; ring
    refine ⟨0, 1, zero_ne_one, ?_, ?_⟩
    · rw [ht2, hm2]; ring
    · rw [ht2, hm2]; ring
  · unfold Splits at hsplit
    simp only [hp2, ↓reduceIte] at hsplit
    rcases hsplit with ⟨x, hx0, hxsq⟩
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have := Nat.le_of_dvd (by norm_num) hdvd
      have := hp.two_le
      omega
    let inv2 : ZMod p := (2 : ZMod p)⁻¹
    have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
    let r₁ : ZMod p := ((t : ZMod p) + x) * inv2
    let r₂ : ZMod p := ((t : ZMod p) - x) * inv2
    have hne : r₁ ≠ r₂ := by
      intro heq
      have hmul := congrArg (fun z => (2 : ZMod p) * z) heq
      have h1 : (2 : ZMod p) * r₁ = (t : ZMod p) + x := by
        dsimp only [r₁]; linear_combination ((t : ZMod p) + x) * h2inv
      have h2 : (2 : ZMod p) * r₂ = (t : ZMod p) - x := by
        dsimp only [r₂]; linear_combination ((t : ZMod p) - x) * h2inv
      rw [h1, h2] at hmul
      have h2x : (2 : ZMod p) * x = 0 := by linear_combination hmul
      rcases mul_eq_zero.mp h2x with h | h
      · exact h2ne h
      · exact hx0 h
    have hxsq' : x ^ 2 = (t : ZMod p) ^ 2 - 4 * (m : ZMod p) := by
      simpa using hxsq
    refine ⟨r₁, r₂, hne, ?_, ?_⟩
    · calc r₁ ^ 2
          = ((t : ZMod p) ^ 2 + 2 * (t : ZMod p) * x + x ^ 2) * inv2 ^ 2 := by dsimp only [r₁]; ring
        _ = (2 * (t : ZMod p) * ((t : ZMod p) + x) - 4 * (m : ZMod p)) * inv2 ^ 2 := by rw [hxsq']; ring
        _ = (t : ZMod p) * ((t : ZMod p) + x) * inv2 * ((2 : ZMod p) * inv2) -
            (m : ZMod p) * ((2 : ZMod p) * inv2) ^ 2 := by ring
        _ = (t : ZMod p) * r₁ - (m : ZMod p) := by rw [h2inv]; dsimp only [r₁]; ring
    · calc r₂ ^ 2
          = ((t : ZMod p) ^ 2 - 2 * (t : ZMod p) * x + x ^ 2) * inv2 ^ 2 := by dsimp only [r₂]; ring
        _ = (2 * (t : ZMod p) * ((t : ZMod p) - x) - 4 * (m : ZMod p)) * inv2 ^ 2 := by rw [hxsq']; ring
        _ = (t : ZMod p) * ((t : ZMod p) - x) * inv2 * ((2 : ZMod p) * inv2) -
            (m : ZMod p) * ((2 : ZMod p) * inv2) ^ 2 := by ring
        _ = (t : ZMod p) * r₂ - (m : ZMod p) := by rw [h2inv]; dsimp only [r₂]; ring

end OMA.P_oeis_a330221_R1_H1

theorem OMA.solution : OMA.R_oeis_a330221_R1.H1 := by
  intro K _ _ hdeg _ p hp hsplit
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ω, b, hb0, hb1⟩ := OMA.P_oeis_a330221_R1_H1.exists_basis_one_omega K hdeg
  let t : ℤ := Algebra.trace ℤ (𝓞 K) ω
  let m : ℤ := Algebra.norm ℤ ω
  have hquad : ω ^ 2 = (t : 𝓞 K) * ω - (m : 𝓞 K) :=
    OMA.P_oeis_a330221_R1_H1.quadratic_relation b ω
  have hdiscr : NumberField.discr K = t ^ 2 - 4 * m := by
    rw [← NumberField.discr_eq_discr K b]
    have hb_eq : (b : Fin 2 → 𝓞 K) = ![1, ω] := by
      funext i; fin_cases i
      · exact hb0
      · exact hb1
    rw [hb_eq, OMA.P_oeis_a330221_R1_H1.discr_one_element b ω]
  rw [hdiscr] at hsplit
  obtain ⟨r₁, r₂, hrne, hr₁, hr₂⟩ :=
    OMA.P_oeis_a330221_R1_H1.exists_distinct_roots hp t m hsplit
  let φ₁ := OMA.P_oeis_a330221_R1_H1.mkModHom ω b hb0 hb1 t m hquad p r₁ hr₁
  let φ₂ := OMA.P_oeis_a330221_R1_H1.mkModHom ω b hb0 hb1 t m hquad p r₂ hr₂
  have hsurj₁ : Function.Surjective φ₁ :=
    OMA.P_oeis_a330221_R1_H1.mkModHom_surjective ω b hb0 hb1 t m hquad p r₁ hr₁
  let P : Ideal (𝓞 K) := RingHom.ker φ₁
  refine ⟨P, ?_, ?_, ?_⟩
  · exact (RingHom.ker_isMaximal_of_surjective φ₁ hsurj₁).isPrime
  · rw [Ideal.absNorm_apply]
    change Nat.card (𝓞 K ⧸ P) = p
    have heq : 𝓞 K ⧸ P ≃+* ZMod p := RingHom.quotientKerEquivOfSurjective hsurj₁
    rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  · intro hle
    let y : 𝓞 K := ω - (r₁.val : 𝓞 K)
    have hyP : y ∈ P := by
      show φ₁ y = 0
      simp only [y, map_sub, map_natCast, ZMod.natCast_zmod_val]
      rw [OMA.P_oeis_a330221_R1_H1.mkModHom_omega]
      exact sub_self r₁
    have hy2 : y ^ 2 ∈ P ^ 2 := by
      rw [pow_two, pow_two]
      exact Ideal.mul_mem_mul hyP hyP
    have hmem : y ^ 2 ∈ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) := hle hy2
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    have hφ₂ : φ₂ (y ^ 2) = 0 := by
      rw [hq, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_pow] at hφ₂
    have hy2' : φ₂ y = 0 := sq_eq_zero_iff.mp hφ₂
    have hval : φ₂ y = r₂ - r₁ := by
      simp only [y, map_sub, map_natCast, ZMod.natCast_zmod_val]
      rw [OMA.P_oeis_a330221_R1_H1.mkModHom_omega]
    rw [hval, sub_eq_zero] at hy2'
    exact hrne hy2'.symm
