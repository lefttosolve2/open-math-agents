import OMAStatements.S_mo_499836
import Mathlib

/-!
Part 1: a rational root of unity has absolute value 1, hence is 1 or -1 with
denominator 1. Part 2: the Eisenstein norm is multiplicative and nonnegative on
integers, and the cube roots of unity are found by solving the two coordinate
equations. Part 3: the n-torsion hypothesis shows that every value of psi is
n-torsion, so psi lifts through iota by choice; injectivity of iota transfers the
identities. Part 4: p divides (x-1)^p, hence x-1 by the Euclid property.
-/

open OMA.S_mo_499836 in
theorem OMA.solution : type_of% @OMA.S_mo_499836.main := by
  have hcube : ∀ t : ℚ, t ^ 3 = 1 → t = 1 := by
    intro t ht
    have h0 : (t - 1) * (t ^ 2 + t + 1) = 0 := by linear_combination ht
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · nlinarith [sq_nonneg (2 * t + 1)]
  have hnorm : ∀ z : ℤ × ℤ, isEisIntUnit z → eisNorm (eisEmbed z) = 1 := by
    rintro ⟨a, b⟩ ⟨⟨c, d⟩, h⟩
    simp only [eisIntMul, Prod.mk.injEq] at h
    have hmul : (a ^ 2 - a * b + b ^ 2) * (c ^ 2 - c * d + d ^ 2) = 1 := by
      have e : (a ^ 2 - a * b + b ^ 2) * (c ^ 2 - c * d + d ^ 2) =
          (a * c - b * d) ^ 2 - (a * c - b * d) * (a * d + b * c - b * d) +
            (a * d + b * c - b * d) ^ 2 := by ring
      rw [e, h.1, h.2]
      norm_num
    have hnn : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
    have hN : a ^ 2 - a * b + b ^ 2 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h1 | h1
      · exact h1
      · omega
    show ((a : ℚ)) ^ 2 - (a : ℚ) * (b : ℚ) + (b : ℚ) ^ 2 = 1
    exact_mod_cast hN
  have hnine : eisNorm (eisEmbed (3, 0)) = 9 := by
    norm_num [eisNorm, eisEmbed]
  have hd : ∀ x : ℚ × ℚ, eisPow x 3 = (1, 0) ↔
      x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, -1) := by
    rintro ⟨a, b⟩
    show eisMul (a, b) (eisMul (a, b) (eisMul (a, b) (1, 0))) = (1, 0) ↔ _
    simp only [eisMul, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have e1 : a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = 1 := by linear_combination h1
      have e2 : 3 * a ^ 2 * b - 3 * a * b ^ 2 = 0 := by linear_combination h2
      have h3 : a * b * (a - b) = 0 := by linear_combination (1 / 3) * e2
      rcases mul_eq_zero.mp h3 with h | h
      · rcases mul_eq_zero.mp h with ha | hb
        · exact Or.inr (Or.inl ⟨ha, hcube b (by linear_combination e1 - (a ^ 2 - 3 * b ^ 2) * ha)⟩)
        · exact Or.inl ⟨hcube a (by linear_combination e1 + (3 * a * b - b ^ 2) * hb), hb⟩
      · have ha : -a = 1 :=
          hcube (-a) (by linear_combination e1 + (-2 * a ^ 2 - 2 * a * b + b ^ 2) * h)
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  have huniq : ∀ z0 : ℤ × ℤ, isEisIntUnit z0 →
      ∃! z : ℤ × ℤ, isEisIntUnit z ∧ eisEmbed z = eisEmbed z0 := by
    intro z0 h0
    refine ⟨z0, ⟨h0, rfl⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨_, h⟩
    simp only [eisEmbed, Prod.mk.injEq, Int.cast_inj] at h
    exact Prod.ext h.1 h.2
  refine ⟨?_, ⟨hnorm, hnine, ?_, hd, ?_⟩, ?_, ⟨?_, by decide, by decide⟩⟩
  · intro N n _ hn q hq
    have h1 : |q| ^ n = 1 := by rw [← abs_pow, hq, abs_one]
    have h2 : |q| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg q) (by omega)).mp h1
    have h3 : q = 1 ∨ q = -1 := eq_or_eq_neg_of_abs_eq h2
    refine ⟨h3, ?_⟩
    have hden : q.den = 1 := by
      rcases h3 with rfl | rfl
      · exact Rat.den_one
      · exact (Rat.den_neg_eq_den 1).trans Rat.den_one
    have hinv : q⁻¹ = q := by
      rcases h3 with rfl | rfl <;> norm_num
    have hq0 : q ≠ 0 := by
      rcases h3 with rfl | rfl <;> norm_num
    refine ⟨hq0, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · rw [hden]
      exact one_dvd _
    · rw [hinv, hden]
      exact one_dvd _
  · intro h
    have h1 := hnorm (3, 0) h
    rw [hnine] at h1
    exact absurd h1 (by norm_num)
  · intro x hx
    rcases (hd x).mp hx with rfl | rfl | rfl
    · have e : eisEmbed (1, 0) = ((1 : ℚ), (0 : ℚ)) := by simp [eisEmbed]
      rw [← e]
      exact huniq (1, 0) ⟨(1, 0), by decide⟩
    · have e : eisEmbed (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [eisEmbed]
      rw [← e]
      exact huniq (0, 1) ⟨(-1, -1), by decide⟩
    · have e : eisEmbed (-1, -1) = ((-1 : ℚ), (-1 : ℚ)) := by simp [eisEmbed]
      rw [← e]
      exact huniq (-1, -1) ⟨(0, 1), by decide⟩
  · intro G M A R invG actM actA actR zeroM addM oneA mulA _ mulR ι n hM1 hM2 _ hιmul hιinj
      hιeq htors hsurj
    refine ⟨?_, ?_, ?_⟩
    · intro φ₁ φ₂ h
      funext x
      exact hιinj _ _ (h x)
    · intro φ hφ heq
      refine ⟨fun x y => ?_, fun g x => ?_⟩
      · show ι (φ (addM x y)) = mulA (ι (φ x)) (ι (φ y))
        rw [hφ x y, hιmul]
      · show actA g (ι (φ (actM (invG g) x))) = ι (φ x)
        rw [← hιeq, ← heq g, hM1]
    · intro ψ hψ hψ0 hinv
      have key : ∀ (k : ℕ) (x : M),
          iterMul oneA mulA k (ψ x) = ψ (iterAdd zeroM addM k x) := by
        intro k x
        induction k with
        | zero => exact hψ0.symm
        | succ k ih =>
          show mulA (ψ x) (iterMul oneA mulA k (ψ x)) = ψ (addM x (iterAdd zeroM addM k x))
          rw [ih, hψ]
      choose φ hφ using fun x => hsurj (ψ x) (by rw [key, htors, hψ0])
      refine ⟨φ, ?_, ?_, hφ⟩
      · intro x y
        apply hιinj
        rw [hιmul, hφ, hφ, hφ]
        exact hψ x y
      · intro g x
        apply hιinj
        rw [hφ, hιeq, hφ]
        have h1 := hinv g (actM g x)
        rw [hM2] at h1
        exact h1.symm
  · intro p hp hprime x h1 h2
    have hpow : ∀ k : ℕ, (p : ℤ) ∣ (x - 1) ^ (k + 1) → (p : ℤ) ∣ x - 1 := by
      intro k
      induction k with
      | zero =>
        intro h
        rw [zero_add, pow_one] at h
        exact h
      | succ k ih =>
        intro h
        rw [pow_succ] at h
        rcases hprime _ _ h with h' | h'
        · exact ih h'
        · exact h'
    have h3 : (p : ℤ) ∣ (x - 1) ^ p := by
      have h4 := dvd_sub h2 h1
      rw [sub_sub_cancel] at h4
      exact h4
    have h5 : (p : ℤ) ∣ (x - 1) ^ ((p - 1) + 1) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact h3
    exact hpow (p - 1) h5
