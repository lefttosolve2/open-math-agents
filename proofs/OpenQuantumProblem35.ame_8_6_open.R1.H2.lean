import OMAReductions.R_OpenQuantumProblem35_ame_8_6_open_R1
import Mathlib

/-!
# Qudit Heisenberg–Weyl Fourier inversion (`OpenQuantumProblem35.ame_8_6_open.R1.H2`)

If a normalized `n`-party state `ψ` of local dimension `d` has vanishing expectation on every
nontrivial Weyl operator `X^a Z^b` supported on the first `m` parties, then its reduction to the
first `m` parties is maximally mixed.

Proof, entrywise.  Write `ρ` for the reduced density matrix and `χ b y = ∏ i, ω^(b i * y i)`.
Splitting a configuration into its first `m` and last `n - m` coordinates turns the hypothesis
into `T a b := ∑ y, χ b y * ρ (y + a) y = 0` for `(a, b) ≠ 0`.  Character orthogonality
`∑ b, χ b y * (χ b y')⁻¹ = d^m · [y = y']` (a product of geometric sums of `d`-th roots of unity)
gives the inversion formula `∑ b, (χ b y')⁻¹ * T a b = d^m · ρ (y' + a) y'`.
Taking `a = x - y ≠ 0` kills the off-diagonal entries, and taking `a = 0` together with
`T 0 0 = Tr ρ = ‖ψ‖² = 1` gives the diagonal entries `1 / d^m`.
-/

namespace OMA.HWInversion

open OpenQuantumProblem35
open scoped BigOperators

/-- The character `χ_b(y) = ∏ i, exp(2πi · b i · y i / d)` of `(ℤ/d)^m`. -/
noncomputable def chi {m d : ℕ} (b y : Config m d) : ℂ :=
  ∏ i : Fin m, Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ))

/-- Coordinatewise shift `y ↦ y + a` modulo `d`. -/
def shift {m d : ℕ} (hd : 0 < d) (a y : Config m d) : Config m d :=
  fun i => ⟨((y i).1 + (a i).1) % d, Nat.mod_lt _ hd⟩

/-- Orthogonality of the characters of `ℤ/d`. -/
lemma char_sum {d : ℕ} (hd : 0 < d) (u v : Fin d) :
    ∑ k : Fin d, Complex.exp (2 * Real.pi * Complex.I * ((k.1 * u.1 : ℕ) : ℂ) / (d : ℂ)) *
      (Complex.exp (2 * Real.pi * Complex.I * ((k.1 * v.1 : ℕ) : ℂ) / (d : ℂ)))⁻¹ =
      if u = v then (d : ℂ) else 0 := by
  have hd' : d ≠ 0 := hd.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d) with hζ
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd'
  have hexp : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (d : ℂ)) = ζ ^ j := by
    intro j
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1; ring
  simp only [hexp]
  have hne : ∀ j : ℕ, ζ ^ j ≠ 0 := fun j => pow_ne_zero _ (hprim.ne_zero hd')
  split_ifs with h
  · subst h
    simp [mul_inv_cancel₀ (hne _)]
  · set η : ℂ := ζ ^ u.1 * (ζ ^ v.1)⁻¹ with hη
    have hterm : ∀ k : Fin d, ζ ^ (k.1 * u.1) * (ζ ^ (k.1 * v.1))⁻¹ = η ^ k.1 := by
      intro k
      rw [hη, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm u.1, mul_comm v.1]
    simp only [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => η ^ k) d]
    have hη1 : η ≠ 1 := by
      intro h1
      apply h
      have h2 : ζ ^ u.1 = ζ ^ v.1 := by
        have := congrArg (· * ζ ^ v.1) h1
        simpa [hη, mul_assoc, inv_mul_cancel₀ (hne v.1)] using this
      exact Fin.ext (hprim.pow_inj u.2 v.2 h2)
    have hηd : η ^ d = 1 := by
      rw [hη, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm u.1, mul_comm v.1, pow_mul,
        pow_mul, hprim.pow_eq_one]
      simp
    have hgs := mul_geom_sum η d
    rw [hηd, sub_self] at hgs
    exact (mul_eq_zero.mp hgs).resolve_left (sub_ne_zero.mpr hη1)

/-- Orthogonality of the characters of `(ℤ/d)^m`. -/
lemma chi_orth {m d : ℕ} (hd : 0 < d) (y y' : Config m d) :
    ∑ b : Config m d, chi b y * (chi b y')⁻¹ =
      if y = y' then (Fintype.card (Config m d) : ℂ) else 0 := by
  have h1 : ∀ b : Config m d, chi b y * (chi b y')⁻¹ =
      ∏ i : Fin m,
        (Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (y' i).1 : ℕ) : ℂ) / (d : ℂ)))⁻¹) := by
    intro b
    simp only [chi, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (i : Fin m) (k : Fin d) =>
    Complex.exp (2 * Real.pi * Complex.I * ((k.1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)) *
    (Complex.exp (2 * Real.pi * Complex.I * ((k.1 * (y' i).1 : ℕ) : ℂ) / (d : ℂ)))⁻¹)]
  simp only [char_sum hd]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma combine_surj {n d m : ℕ} (hm : m ≤ n) (x : Config n d) :
    combineFirst (n := n) (d := d) m hm (fun i => x (leftIndex hm i))
      (fun i => x (rightIndex hm i)) = x := by
  funext j
  by_cases hj : j.1 < m
  · simp [combineFirst, hj, leftIndex]
  · simp only [combineFirst, hj, dite_false, rightIndex]
    congr 1
    apply Fin.ext
    simp only
    omega

/-- Split a sum over all configurations into the first `m` and last `n - m` coordinates. -/
lemma sum_combine {n d m : ℕ} (hm : m ≤ n) (f : Config n d → ℂ) :
    ∑ x, f x = ∑ y : Config m d, ∑ z : Config (n - m) d,
      f (combineFirst (n := n) (d := d) m hm y z) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective
    (fun p : Config m d × Config (n - m) d => combineFirst (n := n) (d := d) m hm p.1 p.2)
    ⟨?_, ?_⟩ _ _ (fun _ => rfl)
  · rintro ⟨y, z⟩ ⟨y', z'⟩ h
    simp only at h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa using congrFun h (leftIndex hm i)
    · simpa using congrFun h (rightIndex hm i)
  · intro x
    exact ⟨(_, _), combine_surj hm x⟩

/-- Fourier inversion on `(ℤ/d)^m`. -/
lemma inversion {m d : ℕ} (hd : 0 < d) (F : Config m d → ℂ) (y' : Config m d) :
    ∑ b : Config m d, (chi b y')⁻¹ * ∑ y : Config m d, chi b y * F y =
      (Fintype.card (Config m d) : ℂ) * F y' := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ y : Config m d, ∑ b : Config m d, (chi b y')⁻¹ * (chi b y * F y) =
      if y = y' then (Fintype.card (Config m d) : ℂ) * F y else 0 := by
    intro y
    have := chi_orth hd y y'
    calc ∑ b : Config m d, (chi b y')⁻¹ * (chi b y * F y)
        = (∑ b : Config m d, chi b y * (chi b y')⁻¹) * F y := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun b _ => by ring)
      _ = _ := by rw [this]; split_ifs <;> simp
  simp only [h]
  simp

end OMA.HWInversion

open OpenQuantumProblem35 OMA.HWInversion in
theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_6_open_R1.H2 := by
  intro n d m hd hm ψ hnorm hyp
  have hd0 : 0 < d := by omega
  -- the hypothesis in Fourier form
  have hT : ∀ a b : Config m d,
      (∑ x : Config n d,
        star (ψ x) *
          (∏ i : Fin m,
            Complex.exp (2 * Real.pi * Complex.I *
              (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
          ψ (fun j =>
            if hj : j.1 < m then
              ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd0⟩
            else x j)) =
      ∑ y : Config m d, chi b y *
        reducedDensityFirst (n := n) (d := d) m hm ψ (shift hd0 a y) y := by
    intro a b
    rw [sum_combine hm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [reducedDensityFirst, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hshift : (fun j : Fin n =>
        if hj : j.1 < m then
          (⟨((combineFirst (n := n) (d := d) m hm y z j).1 + (a ⟨j.1, hj⟩).1) % d,
            Nat.mod_lt _ hd0⟩ : Fin d)
        else combineFirst (n := n) (d := d) m hm y z j) =
        combineFirst (n := n) (d := d) m hm (shift hd0 a y) z := by
      funext j
      by_cases hj : j.1 < m
      · simp [combineFirst, hj, shift]
      · simp [combineFirst, hj]
    rw [hshift]
    simp only [combineFirst_leftIndex, chi]
    ring
  have hcard : (Fintype.card (Config m d) : ℂ) ≠ 0 := by
    rw [card_config]
    exact_mod_cast pow_ne_zero m hd0.ne'
  -- trace
  have htrace : ∑ y : Config m d, reducedDensityFirst (n := n) (d := d) m hm ψ y y = 1 := by
    have h1 := (isNormalized_iff_norm_sq_eq_one ψ).1 hnorm
    rw [EuclideanSpace.norm_sq_eq] at h1
    have h2 : ∀ x : Config n d, ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      simpa using Complex.mul_conj' (ψ x)
    simp only [reducedDensityFirst]
    rw [← sum_combine hm (fun x => ψ x * star (ψ x))]
    simp only [h2]
    rw [← Complex.ofReal_sum, h1]
    simp
  rw [HasMaximallyMixedFirstReduction]
  ext x y
  rw [maximallyMixed_apply]
  split_ifs with hxy
  · subst hxy
    let z0 : Config m d := fun _ => ⟨0, hd0⟩
    have hsh : ∀ y : Config m d, shift hd0 z0 y = y := by
      intro y
      funext i
      apply Fin.ext
      simp [shift, z0, Nat.mod_eq_of_lt (y i).2]
    have hinv := inversion hd0
      (fun y => reducedDensityFirst (n := n) (d := d) m hm ψ (shift hd0 z0 y) y) x
    simp only [hsh] at hinv
    rw [Finset.sum_eq_single z0] at hinv
    · have hchi : ∀ y : Config m d, chi z0 y = 1 := by
        intro y
        simp [chi, z0]
      simp only [hchi, one_mul, inv_one, htrace] at hinv
      field_simp
      rw [mul_comm]
      exact hinv.symm
    · intro b _ hb
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      have hi' : (b i).1 ≠ 0 := fun h0 => hi (Fin.ext h0)
      have h0 := hyp z0 b ⟨i, Or.inr hi'⟩
      rw [hT z0 b] at h0
      simp only [hsh] at h0
      rw [h0, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · let a : Config m d := fun i => ⟨((x i).1 + d - (y i).1) % d, Nat.mod_lt _ hd0⟩
    have hsh : shift hd0 a y = x := by
      funext i
      apply Fin.ext
      simp only [shift, a]
      rw [Nat.add_mod_mod]
      have hy := (y i).2
      have hx := (x i).2
      have : (y i).1 + ((x i).1 + d - (y i).1) = (x i).1 + d := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have hai : (a i).1 ≠ 0 := by
      intro h0
      apply hi
      apply Fin.ext
      have := congrArg Fin.val (congrFun hsh i)
      simp only [shift, h0, add_zero, Nat.mod_eq_of_lt (y i).2] at this
      exact this.symm
    have hinv := inversion hd0
      (fun y => reducedDensityFirst (n := n) (d := d) m hm ψ (shift hd0 a y) y) y
    have hz : ∀ b : Config m d, ∑ y : Config m d, chi b y *
        reducedDensityFirst (n := n) (d := d) m hm ψ (shift hd0 a y) y = 0 := by
      intro b
      rw [← hT a b]
      exact hyp a b ⟨i, Or.inl hai⟩
    simp only [hz, mul_zero, Finset.sum_const_zero, hsh] at hinv
    exact (mul_eq_zero.mp hinv.symm).resolve_left hcard
