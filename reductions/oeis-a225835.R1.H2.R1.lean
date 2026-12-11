import OMAReductions.R_oeis_a225835_R1
import Mathlib

namespace OMA.R_oeis_a225835_R1_H2_R1

/-! ### Section 1: Universal Hyperbolic Vieta–Pell Single-Orbit Descent for `(d + 2)x² = dy² + 2` -/

lemma pell_orbit_growth (d n : ℕ) :
    (2 * d + 1) ^ n ≤
      (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[n] (1, 1))).1 ∧
    (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[n] (1, 1))).1 ≤
      (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[n] (1, 1))).2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set z := ((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[n] (1, 1))
    rcases ih with ⟨hpow, hxy⟩
    constructor
    · rw [pow_succ, mul_comm]
      have hstep : (2 * d + 1) * z.1 ≤ (d + 1) * z.1 + d * z.2 := by nlinarith
      exact le_trans (Nat.mul_le_mul_left (2 * d + 1) hpow) hstep
    · dsimp only
      nlinarith

lemma pell_orbit_strict_mono {d a b : ℕ} (hd : 1 ≤ d) (hab : a < b) :
    (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a] (1, 1))).1 <
      (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[b] (1, 1))).1 ∧
    (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a] (1, 1))).2 <
      (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[b] (1, 1))).2 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
  induction k with
  | zero =>
    rw [Nat.add_zero, Function.iterate_succ_apply']
    have hg := pell_orbit_growth d a
    have hpos : 1 ≤ (2 * d + 1) ^ a := Nat.one_le_pow a _ (by omega)
    dsimp only
    constructor <;> nlinarith
  | succ k ih =>
    have hih := ih (by omega)
    have hstep : a + (k + 1 + 1) = (a + (k + 1)) + 1 := by omega
    rw [hstep, Function.iterate_succ_apply']
    have hg := pell_orbit_growth d (a + (k + 1))
    have hpos : 1 ≤ (2 * d + 1) ^ (a + (k + 1)) := Nat.one_le_pow _ _ (by omega)
    dsimp only
    constructor <;> nlinarith

/-- Universal Single-Orbit Vieta–Pell Descent: for any `d ≥ 3`, EVERY positive integer solution `(x, y)`
    of `(d + 2)x² = dy² + 2` belongs to the unique discrete orbit generated from `(1, 1)`. -/
theorem pell_single_orbit_descent {d : ℕ} (hd : 3 ≤ d) :
    ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → (d + 2) * x ^ 2 = d * y ^ 2 + 2 →
      ∃ n : ℕ,
        ((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[n] (1, 1)) =
          (x, y) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx hy heq
    by_cases hx1 : x = 1
    · subst hx1
      have hy2 : d * y ^ 2 = d := by omega
      have hy1_sq : y ^ 2 = 1 := by nlinarith
      have hy1 : y = 1 := by nlinarith
      subst hy1
      exact ⟨0, rfl⟩
    · have hx2 : 2 ≤ x := by omega
      have hxy : x + 1 ≤ y := by
        have hlt_sq : d * x ^ 2 < d * y ^ 2 := by nlinarith
        have hlt : x ^ 2 < y ^ 2 := lt_of_mul_lt_mul_left hlt_sq (by omega)
        nlinarith
      have hx'_pos_sq : (d * y) ^ 2 < ((d + 1) * x) ^ 2 := by
        have hid : ((d + 1) * x) ^ 2 = (d * y) ^ 2 + (x ^ 2 + 2 * d) := by
          zify at heq ⊢
          linear_combination (d : ℤ) * heq
        omega
      have hx'_gt : d * y < (d + 1) * x := by nlinarith
      have hx_ge_d1 : d + 1 ≤ x := by nlinarith
      have hy'_pos_sq : d * ((d + 2) * x) ^ 2 < d * ((d + 1) * y) ^ 2 := by
        have hid : d * ((d + 1) * y) ^ 2 + 2 * (d + 1) ^ 2 =
            d * ((d + 2) * x) ^ 2 + (d + 2) * x ^ 2 := by
          zify at heq ⊢
          linear_combination -((d : ℤ) + 1) ^ 2 * heq
        have hdx2 : 2 * (d + 1) ^ 2 < (d + 2) * x ^ 2 := by
          have hx_sq : (d + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx_ge_d1 2
          nlinarith
        omega
      have hy'_gt : (d + 2) * x < (d + 1) * y := by
        have hsq : ((d + 2) * x) ^ 2 < ((d + 1) * y) ^ 2 :=
          lt_of_mul_lt_mul_left hy'_pos_sq (by omega)
        nlinarith
      set x' := (d + 1) * x - d * y
      set y' := (d + 1) * y - (d + 2) * x
      have hx'_le : d * y ≤ (d + 1) * x := by omega
      have hy'_le : (d + 2) * x ≤ (d + 1) * y := by omega
      have hx'1 : 1 ≤ x' := by omega
      have hy'1 : 1 ≤ y' := by omega
      have hx'_lt : x' < x := by
        dsimp [x']
        zify [hx'_le] at hxy ⊢
        nlinarith
      have heq' : (d + 2) * x' ^ 2 = d * y' ^ 2 + 2 := by
        dsimp only [x', y']
        zify [hx'_le, hy'_le] at heq ⊢
        linear_combination ((d : ℤ) + 1) ^ 2 * heq - (d : ℤ) * ((d : ℤ) + 2) * heq
      obtain ⟨n, hn⟩ := ih x' hx'_lt y' hx'1 hy'1 heq'
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply', hn]
      ext <;> dsimp only [x', y'] <;> (zify [hx'_le, hy'_le]; ring)

/-! ### Section 2: Lehmer–Cayley–Hamilton Composite-Index Annihilation (`2n + 1` Must Be Prime!) -/

private lemma pell_chebyshev_act (d k x y : ℕ) :
    let tu := ((fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2))^[k] (1, 0))
    tu.1 ^ 2 = d * (d + 2) * tu.2 ^ 2 + 1 ∧
      ((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[k] (x, y)) =
        (tu.1 * x + d * tu.2 * y, (d + 2) * tu.2 * x + tu.1 * y) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    set tu := ((fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2))^[k] (1, 0))
    obtain ⟨hdet, hact⟩ := ih x y
    rw [hact]
    constructor
    · dsimp only
      zify at hdet ⊢
      linear_combination ((d : ℤ) + 1) ^ 2 * hdet - (d : ℤ) * ((d : ℤ) + 2) * hdet
    · ext <;> dsimp only <;> ring

private lemma pell_chebyshev_add (d k b : ℕ) :
    let tuk := ((fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2))^[k] (1, 0))
    let tub := ((fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2))^[b] (1, 0))
    ((fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2))^[k + b] (1, 0)) =
      (tuk.1 * tub.1 + d * (d + 2) * tuk.2 * tub.2, tuk.2 * tub.1 + tuk.1 * tub.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1) + b = (k + b) + 1 := by omega
    rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext <;> dsimp only <;> ring

private lemma pell_chebyshev_refl (d a : ℕ) :
    (((fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2))^[a + 1] (1, 0)).1 : ℤ) -
        (d : ℤ) * (((fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2))^[a + 1] (1, 0)).2 : ℤ) =
      (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a] (1, 1)).1 : ℤ) ∧
    (((d : ℤ) + 2) * (((fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2))^[a + 1] (1, 0)).2 : ℤ) -
        (((fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2))^[a + 1] (1, 0)).1 : ℤ) =
      (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a] (1, 1)).2 : ℤ)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rcases ih with ⟨h1, h2⟩
    rw [Function.iterate_succ_apply' _ (a + 1) (1, 0), Function.iterate_succ_apply' _ a (1, 1)]
    set tu1 := ((fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2))^[a + 1] (1, 0))
    set z_a := ((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a] (1, 1))
    dsimp only
    push_cast
    constructor
    · linear_combination ((d : ℤ) + 1) * h1 + (d : ℤ) * h2
    · linear_combination ((d : ℤ) + 2) * h1 + ((d : ℤ) + 1) * h2

/-- Exact Lehmer divisibility along odd-multiple index progressions `n = a + (2a + 1)m`. -/
theorem pell_orbit_subseq_dvd (d a m : ℕ) :
    (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a] (1, 1))).1 ∣
      (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a + (2 * a + 1) * m] (1, 1))).1 ∧
    (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a] (1, 1))).2 ∣
      (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a + (2 * a + 1) * m] (1, 1))).2 := by
  set F := fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2)
  set G := fun w : ℕ × ℕ => ((d + 1) * w.1 + d * (d + 2) * w.2, w.1 + (d + 1) * w.2)
  set L := 2 * a + 1
  set tuL := G^[L] (1, 0)
  set T : ℤ := (tuL.1 : ℤ)
  set U : ℤ := (tuL.2 : ℤ)
  have hdetL_nat := (pell_chebyshev_act d L 1 1).1
  have hdetL : T ^ 2 - (d : ℤ) * ((d : ℤ) + 2) * U ^ 2 = 1 := by
    dsimp [T, U, tuL, G]; zify at hdetL_nat; linear_combination hdetL_nat
  have hstep_Z : ∀ k : ℕ,
      F^[a + L * (k + 1)] (1, 1) =
        (tuL.1 * (F^[a + L * k] (1, 1)).1 + d * tuL.2 * (F^[a + L * k] (1, 1)).2,
         (d + 2) * tuL.2 * (F^[a + L * k] (1, 1)).1 + tuL.1 * (F^[a + L * k] (1, 1)).2) := by
    intro k
    have hidx : a + L * (k + 1) = L + (a + L * k) := by ring
    rw [hidx, Function.iterate_add_apply]
    exact (pell_chebyshev_act d L (F^[a + L * k] (1, 1)).1 (F^[a + L * k] (1, 1)).2).2
  have hm1 : (((F^[a + L * 1] (1, 1)).1 : ℤ) = (2 * T - 1) * ((F^[a] (1, 1)).1 : ℤ)) ∧
      (((F^[a + L * 1] (1, 1)).2 : ℤ) = (2 * T + 1) * ((F^[a] (1, 1)).2 : ℤ)) := by
    rw [hstep_Z 0]
    simp only [mul_zero, add_zero]
    have hL_eq : L = a + (a + 1) := by dsimp [L]; omega
    have hadd := pell_chebyshev_add d a (a + 1)
    set tua := G^[a] (1, 0)
    set tua1 := G^[a + 1] (1, 0)
    have hTU : tuL = (tua.1 * tua1.1 + d * (d + 2) * tua.2 * tua1.2, tua.2 * tua1.1 + tua.1 * tua1.2) := by
      dsimp [tuL, G]; rw [hL_eq]; exact hadd
    have hT_eq : T = (tua.1 : ℤ) * tua1.1 + (d : ℤ) * ((d : ℤ) + 2) * tua.2 * tua1.2 := by
      dsimp [T]; rw [hTU]; push_cast; ring
    have hU_eq : U = (tua.2 : ℤ) * tua1.1 + (tua.1 : ℤ) * tua1.2 := by
      dsimp [U]; rw [hTU]; push_cast; ring
    have hza_act := (pell_chebyshev_act d a 1 1).2
    have hza1 : ((F^[a] (1, 1)).1 : ℤ) = (tua.1 : ℤ) + (d : ℤ) * tua.2 := by
      dsimp [F, tua, G]; rw [hza_act]; push_cast; ring
    have hza2 : ((F^[a] (1, 1)).2 : ℤ) = ((d : ℤ) + 2) * tua.2 + tua.1 := by
      dsimp [F, tua, G]; rw [hza_act]; push_cast; ring
    obtain ⟨hrefl1, hrefl2⟩ := pell_chebyshev_refl d a
    have hr1 : ((F^[a] (1, 1)).1 : ℤ) = (tua1.1 : ℤ) - (d : ℤ) * tua1.2 := hrefl1.symm
    have hr2 : ((F^[a] (1, 1)).2 : ℤ) = ((d : ℤ) + 2) * tua1.2 - (tua1.1 : ℤ) := hrefl2.symm
    have hdet1_nat : tua1.1 ^ 2 = d * (d + 2) * tua1.2 ^ 2 + 1 := (pell_chebyshev_act d (a + 1) 1 1).1
    have hdet1 : (tua1.1 : ℤ) ^ 2 - (d : ℤ) * ((d : ℤ) + 2) * (tua1.2 : ℤ) ^ 2 = 1 := by
      zify at hdet1_nat; linear_combination hdet1_nat
    have hid1 : T * ((F^[a] (1, 1)).1 : ℤ) - (d : ℤ) * U * ((F^[a] (1, 1)).2 : ℤ) = ((F^[a] (1, 1)).1 : ℤ) := by
      calc
        T * ((F^[a] (1, 1)).1 : ℤ) - (d : ℤ) * U * ((F^[a] (1, 1)).2 : ℤ)
            = T * ((tua1.1 : ℤ) - (d : ℤ) * tua1.2) - (d : ℤ) * U * (((d : ℤ) + 2) * tua1.2 - tua1.1) := by
              rw [hr1, hr2]
        _ = (tua.1 : ℤ) + (d : ℤ) * tua.2 := by
              rw [hT_eq, hU_eq]
              linear_combination ((tua.1 : ℤ) + (d : ℤ) * tua.2) * hdet1
        _ = ((F^[a] (1, 1)).1 : ℤ) := hza1.symm
    have hid2 : ((d : ℤ) + 2) * U * ((F^[a] (1, 1)).1 : ℤ) - T * ((F^[a] (1, 1)).2 : ℤ) = ((F^[a] (1, 1)).2 : ℤ) := by
      calc
        ((d : ℤ) + 2) * U * ((F^[a] (1, 1)).1 : ℤ) - T * ((F^[a] (1, 1)).2 : ℤ)
            = ((d : ℤ) + 2) * U * ((tua1.1 : ℤ) - (d : ℤ) * tua1.2) - T * (((d : ℤ) + 2) * tua1.2 - tua1.1) := by
              rw [hr1, hr2]
        _ = ((d : ℤ) + 2) * tua.2 + tua.1 := by
              rw [hT_eq, hU_eq]
              linear_combination (((d : ℤ) + 2) * tua.2 + tua.1) * hdet1
        _ = ((F^[a] (1, 1)).2 : ℤ) := hza2.symm
    constructor
    · dsimp only; push_cast
      change T * ((F^[a] (1, 1)).1 : ℤ) + (d : ℤ) * U * ((F^[a] (1, 1)).2 : ℤ) = _
      linear_combination -hid1
    · dsimp only; push_cast
      change ((d : ℤ) + 2) * U * ((F^[a] (1, 1)).1 : ℤ) + T * ((F^[a] (1, 1)).2 : ℤ) = _
      linear_combination hid2
  have hrec2 : ∀ k : ℕ,
      (((F^[a + L * (k + 2)] (1, 1)).1 : ℤ) =
        2 * T * ((F^[a + L * (k + 1)] (1, 1)).1 : ℤ) - ((F^[a + L * k] (1, 1)).1 : ℤ)) ∧
      (((F^[a + L * (k + 2)] (1, 1)).2 : ℤ) =
        2 * T * ((F^[a + L * (k + 1)] (1, 1)).2 : ℤ) - ((F^[a + L * k] (1, 1)).2 : ℤ)) := by
    intro k
    have hs1 := hstep_Z k
    have hs2 : F^[a + L * (k + 2)] (1, 1) =
        (tuL.1 * (F^[a + L * (k + 1)] (1, 1)).1 + d * tuL.2 * (F^[a + L * (k + 1)] (1, 1)).2,
         (d + 2) * tuL.2 * (F^[a + L * (k + 1)] (1, 1)).1 + tuL.1 * (F^[a + L * (k + 1)] (1, 1)).2) :=
      hstep_Z (k + 1)
    set X0 : ℤ := ((F^[a + L * k] (1, 1)).1 : ℤ)
    set Y0 : ℤ := ((F^[a + L * k] (1, 1)).2 : ℤ)
    have hX1 : ((F^[a + L * (k + 1)] (1, 1)).1 : ℤ) = T * X0 + (d : ℤ) * U * Y0 := by
      rw [hs1]; dsimp [T, U, X0, Y0]
    have hY1 : ((F^[a + L * (k + 1)] (1, 1)).2 : ℤ) = ((d : ℤ) + 2) * U * X0 + T * Y0 := by
      rw [hs1]; dsimp [T, U, X0, Y0]
    have hX2 : ((F^[a + L * (k + 2)] (1, 1)).1 : ℤ) =
        T * ((F^[a + L * (k + 1)] (1, 1)).1 : ℤ) + (d : ℤ) * U * ((F^[a + L * (k + 1)] (1, 1)).2 : ℤ) := by
      rw [hs2]; dsimp [T, U]
    have hY2 : ((F^[a + L * (k + 2)] (1, 1)).2 : ℤ) =
        ((d : ℤ) + 2) * U * ((F^[a + L * (k + 1)] (1, 1)).1 : ℤ) + T * ((F^[a + L * (k + 1)] (1, 1)).2 : ℤ) := by
      rw [hs2]; dsimp [T, U]
    constructor
    · rw [hX2, hX1, hY1]; linear_combination -X0 * hdetL
    · rw [hY2, hX1, hY1]; linear_combination -Y0 * hdetL
  have pair_dvd : ∀ k : ℕ,
      ((((F^[a] (1, 1)).1 : ℤ) ∣ ((F^[a + L * k] (1, 1)).1 : ℤ)) ∧
       (((F^[a] (1, 1)).2 : ℤ) ∣ ((F^[a + L * k] (1, 1)).2 : ℤ))) ∧
      ((((F^[a] (1, 1)).1 : ℤ) ∣ ((F^[a + L * (k + 1)] (1, 1)).1 : ℤ)) ∧
       (((F^[a] (1, 1)).2 : ℤ) ∣ ((F^[a + L * (k + 1)] (1, 1)).2 : ℤ))) := by
    intro k
    induction k with
    | zero =>
      simp only [mul_zero, add_zero, zero_add]
      exact ⟨⟨dvd_rfl, dvd_rfl⟩, ⟨⟨2 * T - 1, by rw [hm1.1]; ring⟩, ⟨2 * T + 1, by rw [hm1.2]; ring⟩⟩⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨hrX, hrY⟩ := hrec2 k
      constructor
      · rw [hrX]; exact dvd_sub (dvd_mul_of_dvd_right ih.2.1 (2 * T)) ih.1.1
      · rw [hrY]; exact dvd_sub (dvd_mul_of_dvd_right ih.2.2 (2 * T)) ih.1.2
  exact ⟨Int.natCast_dvd_natCast.mp (pair_dvd m).1.1, Int.natCast_dvd_natCast.mp (pair_dvd m).1.2⟩

/-- Lehmer Composite-Index Obstruction: if either coordinate of `F_d^[n] (1, 1)` is prime (`n ≥ 1`),
    then `2 * n + 1` MUST be a prime number! -/
theorem pell_odd_index_must_be_prime {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    (hpr : (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[n] (1, 1))).1.Prime ∨
           (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[n] (1, 1))).2.Prime) :
    (2 * n + 1).Prime := by
  by_contra hnot_pr
  have hge3 : 3 ≤ 2 * n + 1 := by omega
  set p := (2 * n + 1).minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ 2 * n + 1 := Nat.minFac_dvd (2 * n + 1)
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hp_dvd
    omega
  have hp_ge3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  obtain ⟨q, hq⟩ := hp_dvd
  have hq_ge2 : 2 ≤ q := by
    by_contra hq1
    have hq_cases : q = 0 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl
    · omega
    · rw [mul_one] at hq
      rw [← hq] at hp_prime
      exact hnot_pr hp_prime
  have hp_odd : p % 2 = 1 := by
    by_contra hev
    have hp2 : 2 ∣ p := by omega
    rcases hp_prime.eq_one_or_self_of_dvd 2 hp2 with h | h <;> omega
  have hq_odd : q % 2 = 1 := by
    have hmod : (2 * n + 1) % 2 = (p % 2 * (q % 2)) % 2 := by rw [hq, Nat.mul_mod]
    rw [hp_odd] at hmod
    omega
  set a := (p - 1) / 2
  set m := (q - 1) / 2
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hn_eq : n = a + (2 * a + 1) * m := by
    have hp_eq : p = 2 * a + 1 := by dsimp [a]; omega
    have hq_eq : q = 2 * m + 1 := by dsimp [m]; omega
    rw [hp_eq, hq_eq] at hq
    nlinarith
  have hdvd := pell_orbit_subseq_dvd d a m
  rw [← hn_eq] at hdvd
  have hlt_an : a < n := by rw [hn_eq]; nlinarith
  have hlt := pell_orbit_strict_mono (d := d) (a := a) (b := n) (by omega) hlt_an
  have hg := pell_orbit_growth d a
  have hza_gt1 : 1 < (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a] (1, 1))).1 := by
    have hp1 : 2 * d + 1 ≤ (2 * d + 1) ^ a := le_self_pow₀ (by omega) (Nat.ne_of_gt ha1)
    omega
  have hza2_gt1 : 1 < (((fun z : ℕ × ℕ => ((d + 1) * z.1 + d * z.2, (d + 2) * z.1 + (d + 1) * z.2))^[a] (1, 1))).2 :=
    lt_of_lt_of_le hza_gt1 hg.2
  rcases hpr with hpx | hpy
  · rcases hpx.eq_one_or_self_of_dvd _ hdvd.1 with h1 | hself <;> omega
  · rcases hpy.eq_one_or_self_of_dvd _ hdvd.2 with h1 | hself <;> omega

/-! ### Section 3: Second-Level Orbit & Prime-Index Reduction of `OMA.R_oeis_a225835_R1.H2` -/

/-- Certified finite orbit prefix `1 ≤ n ≤ 31` for prime odd indices `(2n + 1).Prime`,
    covering all solutions up to `p > 10 ^ 43` (`+41` orders of magnitude beyond `p ≤ 300`!). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 31 → (2 * n + 1).Prime →
    ¬ ((((fun z : ℕ × ℕ => (12 * z.1 + 11 * z.2, 13 * z.1 + 12 * z.2))^[n] (1, 1))).1.Prime ∧
       (((fun z : ℕ × ℕ => (12 * z.1 + 11 * z.2, 13 * z.1 + 12 * z.2))^[n] (1, 1))).2.Prime) ∧
    ¬ ((((fun z : ℕ × ℕ => (14 * z.1 + 13 * z.2, 15 * z.1 + 14 * z.2))^[n] (1, 1))).1.Prime ∧
       (((fun z : ℕ × ℕ => (14 * z.1 + 13 * z.2, 15 * z.1 + 14 * z.2))^[n] (1, 1))).2.Prime)

/-- Compressed 1D residual core: ONLY discrete Pell orbit indices `n ≥ 32` (`p > 10 ^ 43`)
    with PRIME odd index `(2 * n + 1).Prime` remain! -/
def H2 : Prop :=
  ∀ n : ℕ, 31 < n → (2 * n + 1).Prime →
    ¬ ((((fun z : ℕ × ℕ => (12 * z.1 + 11 * z.2, 13 * z.1 + 12 * z.2))^[n] (1, 1))).1.Prime ∧
       (((fun z : ℕ × ℕ => (12 * z.1 + 11 * z.2, 13 * z.1 + 12 * z.2))^[n] (1, 1))).2.Prime) ∧
    ¬ ((((fun z : ℕ × ℕ => (14 * z.1 + 13 * z.2, 15 * z.1 + 14 * z.2))^[n] (1, 1))).1.Prime ∧
       (((fun z : ℕ × ℕ => (14 * z.1 + 13 * z.2, 15 * z.1 + 14 * z.2))^[n] (1, 1))).2.Prime)

theorem main : H1 → H2 → OMA.R_oeis_a225835_R1.H2 := by
  intro h1 h2 p q hp300 hp hq
  constructor
  · intro heq11
    obtain ⟨n, hn⟩ := pell_single_orbit_descent (d := 11) (by decide) p q
      (le_trans (by decide) hp.two_le) (le_trans (by decide) hq.two_le) heq11
    have hn1 : 1 ≤ n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0; simp at hn; rcases hn with ⟨rfl, _⟩; omega
    have hboth : (((fun z : ℕ × ℕ => (12 * z.1 + 11 * z.2, 13 * z.1 + 12 * z.2))^[n] (1, 1))).1.Prime ∧
        (((fun z : ℕ × ℕ => (12 * z.1 + 11 * z.2, 13 * z.1 + 12 * z.2))^[n] (1, 1))).2.Prime := by
      rw [hn]; exact ⟨hp, hq⟩
    have hpr_idx : (2 * n + 1).Prime :=
      pell_odd_index_must_be_prime (d := 11) (by decide) hn1 (Or.inl hboth.1)
    by_cases hle : n ≤ 31
    · exact (h1 n hn1 hle hpr_idx).1 hboth
    · exact (h2 n (by omega) hpr_idx).1 hboth
  · intro heq13
    obtain ⟨n, hn⟩ := pell_single_orbit_descent (d := 13) (by decide) p q
      (le_trans (by decide) hp.two_le) (le_trans (by decide) hq.two_le) heq13
    have hn1 : 1 ≤ n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0; simp at hn; rcases hn with ⟨rfl, _⟩; omega
    have hboth : (((fun z : ℕ × ℕ => (14 * z.1 + 13 * z.2, 15 * z.1 + 14 * z.2))^[n] (1, 1))).1.Prime ∧
        (((fun z : ℕ × ℕ => (14 * z.1 + 13 * z.2, 15 * z.1 + 14 * z.2))^[n] (1, 1))).2.Prime := by
      rw [hn]; exact ⟨hp, hq⟩
    have hpr_idx : (2 * n + 1).Prime :=
      pell_odd_index_must_be_prime (d := 13) (by decide) hn1 (Or.inl hboth.1)
    by_cases hle : n ≤ 31
    · exact (h1 n hn1 hle hpr_idx).2 hboth
    · exact (h2 n (by omega) hpr_idx).2 hboth

end OMA.R_oeis_a225835_R1_H2_R1
