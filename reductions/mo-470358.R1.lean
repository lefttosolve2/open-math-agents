import OMAStatements.S_mo_470358
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Reduction mo-470358.R1 of shifted convolution in arithmetic progressions
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Shifted convolution of `r₂` in a progression, through lattice points of `SL(2, ℤ)`

Write `n = x² + y²` and `n + 1 = z² + w²`. The integer matrix with rows `(z + x, y + w)` and
`(y - w, z - x)` has determinant `1` and squared Frobenius norm `4 n + 2`, and every matrix of
`SL(2, ℤ)` with squared norm `4 n + 2` arises exactly once: `‖g‖² - 2 det g = (g₀₀ - g₁₁)² + (g₀₁ + g₁₀)²`
forces the parities. This bijection was pointed out by @romechenko (note #612197) and @cphysics2001
(note #949223).

* `H1` (published): hyperbolic lattice-point counting in a finite union of cosets of the principal
  congruence subgroup `Γ(N)`. The number of `g ∈ SL(2, ℤ)` with `g mod N` in a fixed set of residue
  classes and `‖g‖² ≤ T` is asymptotically linear in `T` (Selberg; Duke–Rudnick–Sarnak and
  Eskin–McMullen, Duke Math. J. 1993; effective versions for congruence cosets in Nevo–Sarnak,
  Acta Math. 2010). Mathlib has no hyperbolic lattice-point theorem.
* `H2` (elementary): the bijection above, summed over `n ≤ X` with `n ≡ a (mod q)`.

`main` proves the rest: `‖g‖² mod 4q` only depends on `g mod 2q`, so the matrices of `H2` are those
with `g mod 2q` in a fixed set `S` and `6 ≤ ‖g‖² ≤ 4 X + 2`. Their number is `C (4 X + 2) - C 5`,
where `C T` is the count of `H1`, and the normalized sum tends to `4 c`.
-/

namespace OMA.R_mo_470358_R1

open OMA.S_mo_470358 Filter Topology

private theorem sq_emod_two_mul (q x : ℤ) :
    (x % (2 * q)) ^ 2 % (4 * q) = x ^ 2 % (4 * q) := by
  rw [Int.emod_def x (2 * q)]
  have : (x - 2 * q * (x / (2 * q))) ^ 2
      = x ^ 2 + 4 * q * (q * (x / (2 * q)) ^ 2 - x * (x / (2 * q))) := by ring
  rw [this, Int.add_mul_emod_self_left]

private theorem finite_ball (T : ℤ) :
    {g : Matrix.SpecialLinearGroup (Fin 2) ℤ | ∑ i, ∑ j, g i j ^ 2 ≤ T}.Finite := by
  let f : Matrix.SpecialLinearGroup (Fin 2) ℤ → ℤ × ℤ × ℤ × ℤ :=
    fun g => (g 0 0, g 0 1, g 1 0, g 1 1)
  apply Set.Finite.of_finite_image (f := f)
  · apply ((Set.finite_Icc (-T) T).prod ((Set.finite_Icc (-T) T).prod
      ((Set.finite_Icc (-T) T).prod (Set.finite_Icc (-T) T)))).subset
    rintro _ ⟨g, hg, rfl⟩
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two] at hg
    have h1 := Int.le_self_sq (g 0 0); have h2 := Int.le_self_sq (g 0 1)
    have h3 := Int.le_self_sq (g 1 0); have h4 := Int.le_self_sq (g 1 1)
    have h5 := Int.le_self_sq (-g 0 0); have h6 := Int.le_self_sq (-g 0 1)
    have h7 := Int.le_self_sq (-g 1 0); have h8 := Int.le_self_sq (-g 1 1)
    simp only [neg_sq] at h5 h6 h7 h8
    have := sq_nonneg (g 0 0); have := sq_nonneg (g 0 1)
    have := sq_nonneg (g 1 0); have := sq_nonneg (g 1 1)
    simp only [f, Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · intro g _ h _ hgh
    simp only [f, Prod.mk.injEq] at hgh
    obtain ⟨h00, h01, h10, h11⟩ := hgh
    ext i j
    fin_cases i <;> fin_cases j <;> assumption

private theorem arith (q a X : ℕ) (ha : a < q) (s : ℤ) :
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ n % q = a ∧ s = 4 * (n : ℤ) + 2) ↔
      ((s % (4 * q) = 4 * a + 2 ∧ s ≤ 4 * X + 2) ∧ ¬ (s % (4 * q) = 4 * a + 2 ∧ s ≤ 5)) := by
  constructor
  · rintro ⟨n, h1, h2, h3, rfl⟩
    have hn : (n : ℤ) = q * ((n / q : ℕ) : ℤ) + a := by
      have := Nat.div_add_mod n q
      rw [h3] at this
      exact_mod_cast this.symm
    have hmod : (4 * (n : ℤ) + 2) % (4 * q) = 4 * a + 2 := by
      have : 4 * (n : ℤ) + 2 = (4 * a + 2) + 4 * q * ((n / q : ℕ) : ℤ) := by rw [hn]; ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega)]
    exact ⟨⟨hmod, by omega⟩, fun h => by omega⟩
  · rintro ⟨⟨hmod, hle⟩, hnot⟩
    have h6 : 6 ≤ s := by
      by_contra h
      exact hnot ⟨hmod, by omega⟩
    have hs : s = (4 * a + 2) + 4 * q * (s / (4 * q)) := by
      have := Int.emod_def s (4 * q)
      rw [hmod] at this
      linarith
    have ht : 0 ≤ s / (4 * q) := by
      by_contra h
      have : 4 * (q : ℤ) * (s / (4 * q)) ≤ -(4 * q) := by nlinarith
      omega
    lift s / (4 * q) to ℕ using ht with t ht'
    refine ⟨a + q * t, ?_, ?_, ?_, ?_⟩
    · have : s = 4 * ((a + q * t : ℕ) : ℤ) + 2 := by push_cast; linarith
      omega
    · have : s = 4 * ((a + q * t : ℕ) : ℤ) + 2 := by push_cast; linarith
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · push_cast; linarith

/-- Published (hyperbolic lattice points in congruence cosets, see the module docstring): for every
`N ≥ 1` and every set `S` of residue classes of `SL(2, ℤ/N)`, the number of `g ∈ SL(2, ℤ)` with
`g mod N ∈ S` and squared Frobenius norm at most `T` is `c T + o(T)`. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ S : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)), ∃ c : ℝ,
    Tendsto (fun T : ℕ => (Nat.card {g : Matrix.SpecialLinearGroup (Fin 2) ℤ //
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) g ∈ S ∧
        ∑ i, ∑ j, g i j ^ 2 ≤ (T : ℤ)} : ℝ) / T) atTop (𝓝 c)

/-- Elementary: the shifted convolution counts the matrices of `SL(2, ℤ)` with squared Frobenius
norm `4 n + 2` for `1 ≤ n ≤ X`, `n ≡ a (mod q)`. -/
def H2 : Prop :=
  ∀ q a X : ℕ, correlation q a X = Nat.card {g : Matrix.SpecialLinearGroup (Fin 2) ℤ //
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ n % q = a ∧ ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2}

theorem main : H1 → H2 → type_of% @OMA.S_mo_470358.main := by
  intro h1 h2 q hq a
  have : NeZero (2 * q) := ⟨by omega⟩
  let S : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 * q))) :=
    {h | (∑ i, ∑ j, ((h i j).val : ℤ) ^ 2) % (4 * q) = 4 * (a.val : ℤ) + 2}
  obtain ⟨c, hc⟩ := h1 (2 * q) (by omega) S
  have memS : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 * q))) g ∈ S ↔
        (∑ i, ∑ j, g i j ^ 2) % (4 * q) = 4 * (a.val : ℤ) + 2 := by
    intro g
    have key : (∑ i, ∑ j, (((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 * q))) g)
        i j).val : ℤ) ^ 2) % (4 * q) = (∑ i, ∑ j, g i j ^ 2) % (4 * q) := by
      simp only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
        eq_intCast, ZMod.val_intCast, Fin.sum_univ_two]
      have e : ∀ x : ℤ, Int.ModEq (4 * q) ((x % ((2 * q : ℕ) : ℤ)) ^ 2) (x ^ 2) := by
        intro x
        have := sq_emod_two_mul q x
        push_cast
        exact this
      exact ((e _).add (e _)).add ((e _).add (e _))
    simp only [S, Set.mem_ofPred_eq]
    rw [key]
  -- the count of `H1` for the set `S`
  let A : ℕ → Set (Matrix.SpecialLinearGroup (Fin 2) ℤ) := fun T =>
    {g | Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 * q))) g ∈ S ∧
      ∑ i, ∑ j, g i j ^ 2 ≤ (T : ℤ)}
  have hA : ∀ T, (A T).Finite := fun T =>
    (finite_ball T).subset fun g hg => hg.2
  have hsub : ∀ X : ℕ, 1 ≤ X → A 5 ⊆ A (4 * X + 2) := by
    intro X hX g hg
    exact ⟨hg.1, by have := hg.2; push_cast at this ⊢; omega⟩
  have hcount : ∀ X : ℕ, 1 ≤ X →
      (correlation q a.val X : ℝ) = ((A (4 * X + 2)).ncard : ℝ) - ((A 5).ncard : ℝ) := by
    intro X hX
    have hset : {g : Matrix.SpecialLinearGroup (Fin 2) ℤ |
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ n % q = a.val ∧ ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2} =
        A (4 * X + 2) \ A 5 := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, A, memS]
      rw [arith q a.val X a.isLt]
      push_cast
      rfl
    have e1 : Nat.card {g : Matrix.SpecialLinearGroup (Fin 2) ℤ //
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ n % q = a.val ∧ ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2} =
        (A (4 * X + 2) \ A 5).ncard := by
      rw [← hset, ← Nat.card_coe_set_eq]
      rfl
    rw [h2, e1, Set.ncard_sdiff (hsub X hX) (hA 5),
      Nat.cast_sub (Set.ncard_le_ncard (hsub X hX) (hA _))]
  have hC : ∀ T : ℕ, Nat.card {g : Matrix.SpecialLinearGroup (Fin 2) ℤ //
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 * q))) g ∈ S ∧
        ∑ i, ∑ j, g i j ^ 2 ≤ (T : ℤ)} = (A T).ncard := by
    intro T
    rw [← Nat.card_coe_set_eq]
    rfl
  simp only [hC] at hc
  refine ⟨4 * c, ?_⟩
  have t1 : Tendsto (fun X : ℕ => ((A (4 * X + 2)).ncard : ℝ) / ((4 * X + 2 : ℕ) : ℝ))
      atTop (𝓝 c) :=
    hc.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun x hx => by omega⟩)
  have t2 : Tendsto (fun X : ℕ => ((4 * X + 2 : ℕ) : ℝ) / X) atTop (𝓝 4) := by
    have : Tendsto (fun X : ℕ => (4 : ℝ) + 2 / X) atTop (𝓝 (4 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have : (X : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have t3 := (t1.mul t2).sub (tendsto_const_div_atTop_nhds_zero_nat ((A 5).ncard : ℝ))
  rw [mul_comm c 4, sub_zero] at t3
  refine t3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  rw [hcount X hX]
  have h1' : ((4 * X + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2' : (X : ℝ) ≠ 0 := by positivity
  field_simp

end OMA.R_mo_470358_R1
