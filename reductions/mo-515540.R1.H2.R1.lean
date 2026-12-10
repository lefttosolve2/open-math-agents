import OMAReductions.R_mo_515540_R1
import Mathlib

/-!
A sufficient one-point condition for the Lambert-root Fejér block estimate.
A term of size at least `q` at the right endpoint pays for the entire block,
since every other Fejér term is nonnegative. The remaining estimate compares
one oscillatory numerator with the squared distance to an integer. In
particular, a nonpositive numerator cosine and a centered distance at most
`1 / sqrt (96 * q^3)` suffice.

The finite Fejér identity below is adapted from the merged sibling proof
by @Vaskrokodile, crediting @bouchetcyril-commits (PR #214952). The Lambert-root
and Fejér formulation is from @mwiederrecht (PR #137539), with the shrinking
target credited there to @bepolabs (#448802) and @sarrazola (#488175).
-/

namespace OMA.R_mo_515540_R1_H2_R1

open Finset

private theorem cos_second (t a : ℝ) :
    Real.cos ((t + 2) * a) + Real.cos (t * a) =
      2 * Real.cos ((t + 1) * a) * Real.cos a := by
  rw [show (t + 2) * a = (t + 1) * a + a by ring,
    show t * a = (t + 1) * a - a by ring, Real.cos_add, Real.cos_sub]
  ring

private theorem dirichlet_mul (N : ℕ) (a : ℝ) :
    (1 - Real.cos a) *
        (1 + 2 * ∑ h ∈ range N, Real.cos (((h : ℝ) + 1) * a)) =
      Real.cos ((N : ℝ) * a) - Real.cos (((N : ℝ) + 1) * a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    nlinarith [cos_second (N : ℝ) a]

private noncomputable def weighted (N : ℕ) (a : ℝ) : ℝ :=
  (N : ℝ) + 1 + 2 * ∑ h ∈ range N,
    ((N : ℝ) - (h : ℝ)) * Real.cos (((h : ℝ) + 1) * a)

private theorem weighted_succ (N : ℕ) (a : ℝ) :
    weighted (N + 1) a = weighted N a +
      (1 + 2 * ∑ h ∈ range (N + 1), Real.cos (((h : ℝ) + 1) * a)) := by
  simp only [weighted, sum_range_succ, Nat.cast_add, Nat.cast_one]
  have hsum :
      (∑ h ∈ range N, ((N : ℝ) + 1 - (h : ℝ)) *
        Real.cos (((h : ℝ) + 1) * a)) =
      (∑ h ∈ range N, ((N : ℝ) - (h : ℝ)) *
        Real.cos (((h : ℝ) + 1) * a)) +
      ∑ h ∈ range N, Real.cos (((h : ℝ) + 1) * a) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    ring
  rw [hsum]
  ring

private theorem weighted_mul (N : ℕ) (a : ℝ) :
    (1 - Real.cos a) * weighted N a =
      1 - Real.cos (((N : ℝ) + 1) * a) := by
  induction N with
  | zero => simp [weighted]
  | succ N ih =>
    rw [weighted_succ, mul_add, ih, dirichlet_mul]
    push_cast
    ring

private theorem sum_Icc_one (N : ℕ) (f : ℕ → ℝ) :
    (∑ h ∈ Icc 1 N, f h) = ∑ h ∈ range N, f (h + 1) := by
  symm
  refine sum_bij (fun h _ => h + 1) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_range] at hh
    simp only [mem_Icc]
    omega
  · intro i _ j _ hij
    omega
  · intro h hh
    simp only [mem_Icc] at hh
    refine ⟨h - 1, ?_, ?_⟩
    · simp only [mem_range]; omega
    · omega
  · intro h _
    rfl

private noncomputable def kernel (N : ℕ) (a : ℝ) : ℝ :=
  1 + 2 * ∑ h ∈ Icc 1 N,
    (1 - (h : ℝ) / ((N : ℝ) + 1)) * Real.cos ((h : ℝ) * a)

private theorem kernel_mul (N : ℕ) (a : ℝ) :
    kernel N a * ((N : ℝ) + 1) = weighted N a := by
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [kernel, sum_Icc_one]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ = (N : ℝ) + 1 + 2 * ∑ h ∈ range N,
        ((1 - ((h : ℝ) + 1) / ((N : ℝ) + 1)) *
          Real.cos (((h : ℝ) + 1) * a) * ((N : ℝ) + 1)) := by
      rw [← sum_mul]
      ring
    _ = weighted N a := by
      unfold weighted
      congr 1
      congr 1
      apply sum_congr rfl
      intro h _
      field_simp
      ring

private theorem kernel_identity (N : ℕ) (a : ℝ) :
    ((1 - Real.cos a) * ((N : ℝ) + 1)) * kernel N a =
      1 - Real.cos (((N : ℝ) + 1) * a) := by
  calc
    _ = (1 - Real.cos a) * (kernel N a * ((N : ℝ) + 1)) := by ring
    _ = _ := by rw [kernel_mul, weighted_mul]

private theorem kernel_lattice (N : ℕ) (a : ℝ) (ha : Real.cos a = 1) :
    kernel N a = (N : ℝ) + 1 := by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff a).mp ha
  have hk' : a = (k : ℝ) * (2 * Real.pi) := by linarith only [hk]
  have hc (h : ℕ) : Real.cos (((h : ℝ) + 1) * a) = 1 := by
    have he : ((h : ℝ) + 1) * a =
        0 + (((h : ℤ) + 1) * k : ℤ) * (2 * Real.pi) := by
      rw [hk']
      push_cast
      ring
    rw [he, Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hw (n : ℕ) : weighted n a = ((n : ℝ) + 1) ^ 2 := by
    induction n with
    | zero => norm_num [weighted]
    | succ n ih =>
      rw [weighted_succ, ih]
      simp only [hc, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      ring
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  calc
    kernel N a = ((N : ℝ) + 1) ^ 2 / ((N : ℝ) + 1) :=
      (eq_div_iff hN).2 (by rw [kernel_mul, hw])
    _ = _ := by field_simp

private theorem kernel_nonneg (N : ℕ) (a : ℝ) : 0 ≤ kernel N a := by
  rcases eq_or_lt_of_le (Real.cos_le_one a) with h | h
  · rw [kernel_lattice N a h]
    positivity
  · have hd : 0 < (1 - Real.cos a) * ((N : ℝ) + 1) :=
      mul_pos (sub_pos.mpr h) (by positivity)
    apply nonneg_of_mul_nonneg_right _ hd
    rw [kernel_identity]
    exact sub_nonneg.mpr (Real.cos_le_one _)

private theorem kernel_center (N : ℕ) (y : ℝ) (z : ℤ) :
    kernel N (2 * Real.pi * y) = kernel N (2 * Real.pi * (y - z)) := by
  unfold kernel
  congr 1
  congr 1
  apply sum_congr rfl
  intro h _
  congr 1
  rw [show (h : ℝ) * (2 * Real.pi * y) =
      (h : ℝ) * (2 * Real.pi * (y - z)) + (((h : ℤ) * z : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast
    ring, Real.cos_add_int_mul_two_pi]

private theorem denominator_bound (q : ℕ) (hq : 3 ≤ q) (d : ℝ) :
    ((1 - Real.cos (2 * Real.pi * d)) * (((2 * q ^ 2 : ℕ) : ℝ) + 1)) * (q : ℝ) ≤
      96 * (q : ℝ) ^ 3 * d ^ 2 := by
  have hs : Real.sin (Real.pi * d) ^ 2 ≤ (Real.pi * d) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg (Real.sin (Real.pi * d)))
      (abs_nonneg (Real.pi * d))).2 (Real.abs_sin_le_abs (x := Real.pi * d))
    simpa only [sq_abs] using h
  have hp : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hc : 1 - Real.cos (2 * Real.pi * d) ≤ 32 * d ^ 2 := by
    rw [show 2 * Real.pi * d = 2 * (Real.pi * d) by ring, Real.cos_two_mul_eq_one_sub]
    have hb := mul_le_mul_of_nonneg_right hp (sq_nonneg d)
    rw [mul_pow] at hs
    linarith
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith [sq_nonneg ((q : ℝ) - 1)]
  have hN : (((2 * q ^ 2 : ℕ) : ℝ) + 1) ≤ 3 * (q : ℝ) ^ 2 := by
    push_cast
    linarith
  calc
    _ ≤ (32 * d ^ 2 * (3 * (q : ℝ) ^ 2)) * (q : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hc hN (by positivity) (by positivity))
        (Nat.cast_nonneg q)
    _ = _ := by ring

private theorem endpoint_bound (q : ℕ) (hq : 3 ≤ q) (d : ℝ)
    (h : 96 * (q : ℝ) ^ 3 * d ^ 2 ≤
      1 - Real.cos ((((2 * q ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.pi * d))) :
    (q : ℝ) ≤ kernel (2 * q ^ 2) (2 * Real.pi * d) := by
  rcases eq_or_lt_of_le (Real.cos_le_one (2 * Real.pi * d)) with he | he
  · rw [kernel_lattice _ _ he]
    have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
    push_cast
    nlinarith [sq_nonneg ((q : ℝ) - 1)]
  · have hD : 0 < (1 - Real.cos (2 * Real.pi * d)) * (((2 * q ^ 2 : ℕ) : ℝ) + 1) :=
      mul_pos (sub_pos.mpr he) (by positivity)
    have hb := (denominator_bound q hq d).trans h
    rw [← kernel_identity] at hb
    exact (mul_le_mul_iff_right₀ hD).mp hb

private noncomputable def phaseSum (q : ℕ) (t : ℝ) : ℝ :=
  ∑ h ∈ Icc (1 : ℕ) (2 * q ^ 2),
    (1 - (h : ℝ) / ((2 * q ^ 2 + 1 : ℕ) : ℝ)) *
      Real.cos (2 * Real.pi * (h : ℝ) * (t + 1 / (2 * (q : ℝ))))

private theorem kernel_phase (q : ℕ) (t : ℝ) :
    kernel (2 * q ^ 2) (2 * Real.pi * (t + 1 / (2 * (q : ℝ)))) = 1 + 2 * phaseSum q t := by
  unfold kernel phaseSum
  push_cast
  congr 1
  congr 1
  apply sum_congr rfl
  intro h _
  congr 1
  ring

private noncomputable def offset (q : ℕ) (t : ℝ) (z : ℤ) : ℝ :=
  t + 1 / (2 * (q : ℝ)) - (z : ℝ)

/-- The centered window of radius `1 / sqrt (96 * q^3)` contains arbitrarily late roots. -/
def H1 : Prop :=
  ∀ Q : ℕ, 3 ≤ Q → ∃ q : ℕ, Q ≤ q ∧ ∃ t : ℝ,
    3 ≤ t ∧ t = (q : ℝ) * Real.log t ∧ ∃ z : ℤ,
      96 * (q : ℝ) ^ 3 * (offset q t z) ^ 2 ≤ 1

/-- Eventually the numerator dominates the squared-distance bound on the window. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ q ≥ B, ∀ (t : ℝ) (z : ℤ),
    3 ≤ t → t = (q : ℝ) * Real.log t →
    let d := offset q t z
    96 * (q : ℝ) ^ 3 * d ^ 2 ≤ 1 →
      96 * (q : ℝ) ^ 3 * d ^ 2 ≤
        1 - Real.cos ((((2 * q ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.pi * d))

theorem main : H1 → H2 → OMA.R_mo_515540_R1.H2 := by
  intro hits ⟨B, phase⟩ Q hQ
  obtain ⟨M, hBM, x, hx, hroot, z, hz⟩ := hits (max Q B) (hQ.trans (le_max_left Q B))
  have hQM : Q ≤ M := (le_max_left Q B).trans hBM
  have hphase := phase M ((le_max_right Q B).trans hBM) x z hx hroot hz
  have hM : 3 ≤ M := hQ.trans hQM
  refine ⟨M, hQM, fun t ht => ?_⟩
  have htM : t M = x := by
    obtain ⟨r, _, hunique⟩ := OMA.R_mo_515540_R1.existsUnique_lambert_root hM
    exact (hunique (t M) (ht M hQM le_rfl)).trans (hunique x ⟨hx, hroot⟩).symm
  let K (q : ℕ) := kernel (2 * q ^ 2) (2 * Real.pi * (t q + 1 / (2 * (q : ℝ))))
  have hlarge : (M : ℝ) ≤ K M := by
    dsimp [K]
    rw [htM, kernel_center _ _ z]
    exact endpoint_bound M hM _ hphase
  have hmass : (M : ℝ) ≤ ∑ q ∈ Icc Q M, K q :=
    hlarge.trans (single_le_sum (f := K) (fun q _ => kernel_nonneg _ _) (mem_Icc.mpr ⟨hQM, le_rfl⟩))
  have hcard : (Icc Q M).card = M - Q + 1 := by rw [Nat.card_Icc]; omega
  have hcount : ((M - Q + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (show M - Q + 1 ≤ M by omega)
  have hsum : (∑ q ∈ Icc Q M, K q) =
      ((M - Q + 1 : ℕ) : ℝ) + 2 * ∑ q ∈ Icc Q M, phaseSum q (t q) := by
    simp only [K, kernel_phase, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, hcard]
  rw [hsum] at hmass
  change -(((M - Q + 1 : ℕ) : ℝ) / 4) ≤ ∑ q ∈ Icc Q M, phaseSum q (t q)
  linarith

end OMA.R_mo_515540_R1_H2_R1
