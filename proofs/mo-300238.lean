import OMAStatements.S_mo_300238
import Mathlib

/-!
# Refutation for MathOverflow 300238

Source: https://mathoverflow.net/questions/300238

We refute `OMA.S_mo_300238.main` at `p = 2`, `q = 3`, `n = 2` (so `N = 6`).
Projecting `M₂(ZMod 6) → M₂(ZMod 2)`, any two matrices `s̄, t̄` either are both invertible
(in which case every product `s̄₁ * t̄₁ * s̄₂ * t̄₂ * s̄₃` is invertible and cannot equal `0`),
or at least one (say `s̄`) is singular, in which case every invertible matrix represented by a
five-factor word must use `s̄_i = 1` (`0`-th power) and therefore be a product of powers of the
other generator `t̄`, forcing all represented invertible matrices to commute. Yet `M₂(ZMod 2)`
contains the non-commuting invertible lifts `![![1, 1], ![0, 1]]` and `![![1, 0], ![1, 1]]`.
-/

namespace OMA.P_mo_300238

open OMA.S_mo_300238

private lemma commute_of_isIntegerPower {M : Type} [Monoid M] {a u v : M}
    (hu : IsIntegerPower a u) (hv : IsIntegerPower a v) : Commute u v := by
  rcases hu with ⟨j, rfl⟩ | ⟨b₁, h1, h1', j, rfl⟩ <;>
    rcases hv with ⟨k, rfl⟩ | ⟨b₂, h2, h2', k, rfl⟩
  · exact (Commute.refl a).pow_pow j k
  · have hab : Commute a b₂ := h2.trans h2'.symm
    exact hab.pow_pow j k
  · have hab : Commute b₁ a := h1'.trans h1.symm
    exact hab.pow_pow j k
  · have hb : b₁ = b₂ := by
      calc b₁ = b₁ * (a * b₂) := by rw [h2, mul_one]
        _ = (b₁ * a) * b₂ := by rw [mul_assoc]
        _ = b₂ := by rw [h1', one_mul]
    rw [hb]
    exact (Commute.refl b₂).pow_pow j k

private lemma det_ne_zero_of_isIntegerPower {K : Type} [Field K] {n : ℕ}
    {a v : Matrix (Fin n) (Fin n) K} (ha : a.det ≠ 0) (hv : IsIntegerPower a v) :
    v.det ≠ 0 := by
  rcases hv with ⟨k, rfl⟩ | ⟨b, h1, _, k, rfl⟩
  · rw [Matrix.det_pow]
    exact pow_ne_zero k ha
  · have hdet : a.det * b.det = 1 := by
      rw [← Matrix.det_mul, h1, Matrix.det_one]
    have hb : b.det ≠ 0 := right_ne_zero_of_mul (by rw [hdet]; exact one_ne_zero)
    rw [Matrix.det_pow]
    exact pow_ne_zero k hb

private lemma eq_one_of_det_eq_zero_of_isIntegerPower {K : Type} [Field K] {n : ℕ}
    {a v : Matrix (Fin n) (Fin n) K} (ha : a.det = 0) (hv : IsIntegerPower a v)
    (hvd : v.det ≠ 0) : v = 1 := by
  rcases hv with ⟨k, rfl⟩ | ⟨b, h1, _, k, rfl⟩
  · cases k with
    | zero => simp
    | succ k =>
      exfalso
      apply hvd
      rw [Matrix.det_pow, ha, zero_pow (Nat.succ_ne_zero k)]
  · exfalso
    have hdet : a.det * b.det = 1 := by
      rw [← Matrix.det_mul, h1, Matrix.det_one]
    rw [ha, zero_mul] at hdet
    exact zero_ne_one hdet

private lemma isIntegerPower_map {M N : Type} [Monoid M] [Monoid N] (f : M →* N)
    {a v : M} (hv : IsIntegerPower a v) : IsIntegerPower (f a) (f v) := by
  rcases hv with ⟨k, rfl⟩ | ⟨b, h1, h2, k, rfl⟩
  · exact Or.inl ⟨k, map_pow f a k⟩
  · refine Or.inr ⟨f b, ?_, ?_, k, map_pow f b k⟩
    · rw [← map_mul, h1, map_one]
    · rw [← map_mul, h2, map_one]

private theorem mo_300238_disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro hmain
  obtain ⟨s, t, hrep⟩ := hmain 2 3 2 Nat.prime_two Nat.prime_three (by norm_num)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : ZMod (2 * 3) →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 2 * 3) (ZMod 2)
  let Φ : Matrix (Fin 2) (Fin 2) (ZMod (2 * 3)) →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    φ.mapMatrix
  let E₁₂ : Matrix (Fin 2) (Fin 2) (ZMod (2 * 3)) :=
    Matrix.of fun r c => if r = 1 ∧ c = 0 then 0 else 1
  let E₂₁ : Matrix (Fin 2) (Fin 2) (ZMod (2 * 3)) :=
    Matrix.of fun r c => if r = 0 ∧ c = 1 then 0 else 1
  have hE₁₂_det : (Φ E₁₂).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [Φ, φ, E₁₂]
  have hE₂₁_det : (Φ E₂₁).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [Φ, φ, E₂₁]
  have hnoncomm : Φ E₁₂ * Φ E₂₁ ≠ Φ E₂₁ * Φ E₁₂ := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 0) heq
    simp [Φ, φ, E₁₂, E₂₁, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact absurd h00 (by rw [show (2 : ZMod 2) = 0 from rfl]; exact zero_ne_one)
  have hΦ_rep : ∀ x : Matrix (Fin 2) (Fin 2) (ZMod (2 * 3)),
      HasRepresentation (Φ s) (Φ t) (Φ x) := by
    intro x
    obtain ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, rfl⟩ := hrep x
    refine ⟨Φ s₁, Φ t₁, Φ s₂, Φ t₂, Φ s₃,
      isIntegerPower_map Φ.toMonoidHom hs₁,
      isIntegerPower_map Φ.toMonoidHom ht₁,
      isIntegerPower_map Φ.toMonoidHom hs₂,
      isIntegerPower_map Φ.toMonoidHom ht₂,
      isIntegerPower_map Φ.toMonoidHom hs₃, ?_⟩
    simp only [map_mul]
  by_cases hs : (Φ s).det = 0
  · have hpower_t : ∀ x : Matrix (Fin 2) (Fin 2) (ZMod (2 * 3)),
        (Φ x).det ≠ 0 → ∃ t₁ t₂, IsIntegerPower (Φ t) t₁ ∧ IsIntegerPower (Φ t) t₂ ∧
          Φ x = t₁ * t₂ := by
      intro x hxd
      obtain ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, hxeq⟩ := hΦ_rep x
      have hdet : s₁.det * t₁.det * s₂.det * t₂.det * s₃.det ≠ 0 := by
        simpa only [hxeq, Matrix.det_mul] using hxd
      have hs₁1 : s₁ = 1 := eq_one_of_det_eq_zero_of_isIntegerPower hs hs₁
        (by intro h; apply hdet; simp [h])
      have hs₂1 : s₂ = 1 := eq_one_of_det_eq_zero_of_isIntegerPower hs hs₂
        (by intro h; apply hdet; simp [h])
      have hs₃1 : s₃ = 1 := eq_one_of_det_eq_zero_of_isIntegerPower hs hs₃
        (by intro h; apply hdet; simp [h])
      refine ⟨t₁, t₂, ht₁, ht₂, ?_⟩
      rw [hxeq, hs₁1, hs₂1, hs₃1]
      simp
    obtain ⟨a₁, a₂, ha₁, ha₂, hA⟩ := hpower_t E₁₂ hE₁₂_det
    obtain ⟨b₁, b₂, hb₁, hb₂, hB⟩ := hpower_t E₂₁ hE₂₁_det
    apply hnoncomm
    rw [hA, hB]
    have c11 := commute_of_isIntegerPower ha₁ hb₁
    have c12 := commute_of_isIntegerPower ha₁ hb₂
    have c21 := commute_of_isIntegerPower ha₂ hb₁
    have c22 := commute_of_isIntegerPower ha₂ hb₂
    calc a₁ * a₂ * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by simp only [mul_assoc]
      _ = a₁ * (b₁ * a₂) * b₂ := by rw [c21.eq]
      _ = (a₁ * b₁) * (a₂ * b₂) := by simp only [mul_assoc]
      _ = (b₁ * a₁) * (b₂ * a₂) := by rw [c11.eq, c22.eq]
      _ = b₁ * (a₁ * b₂) * a₂ := by simp only [mul_assoc]
      _ = b₁ * (b₂ * a₁) * a₂ := by rw [c12.eq]
      _ = b₁ * b₂ * (a₁ * a₂) := by simp only [mul_assoc]
  · by_cases ht : (Φ t).det = 0
    · have hpower_s : ∀ x : Matrix (Fin 2) (Fin 2) (ZMod (2 * 3)),
          (Φ x).det ≠ 0 → ∃ s₁ s₂ s₃, IsIntegerPower (Φ s) s₁ ∧ IsIntegerPower (Φ s) s₂ ∧
            IsIntegerPower (Φ s) s₃ ∧ Φ x = s₁ * s₂ * s₃ := by
        intro x hxd
        obtain ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, hxeq⟩ := hΦ_rep x
        have hdet : s₁.det * t₁.det * s₂.det * t₂.det * s₃.det ≠ 0 := by
          simpa only [hxeq, Matrix.det_mul] using hxd
        have ht₁1 : t₁ = 1 := eq_one_of_det_eq_zero_of_isIntegerPower ht ht₁
          (by intro h; apply hdet; simp [h])
        have ht₂1 : t₂ = 1 := eq_one_of_det_eq_zero_of_isIntegerPower ht ht₂
          (by intro h; apply hdet; simp [h])
        refine ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, ?_⟩
        rw [hxeq, ht₁1, ht₂1]
        simp [mul_assoc]
      obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hA⟩ := hpower_s E₁₂ hE₁₂_det
      obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hB⟩ := hpower_s E₂₁ hE₂₁_det
      apply hnoncomm
      rw [hA, hB]
      have c11 := (commute_of_isIntegerPower ha₁ hb₁).eq
      have c12 := (commute_of_isIntegerPower ha₁ hb₂).eq
      have c13 := (commute_of_isIntegerPower ha₁ hb₃).eq
      have c21 := (commute_of_isIntegerPower ha₂ hb₁).eq
      have c22 := (commute_of_isIntegerPower ha₂ hb₂).eq
      have c23 := (commute_of_isIntegerPower ha₂ hb₃).eq
      have c31 := (commute_of_isIntegerPower ha₃ hb₁).eq
      have c32 := (commute_of_isIntegerPower ha₃ hb₂).eq
      have c33 := (commute_of_isIntegerPower ha₃ hb₃).eq
      calc a₁ * a₂ * a₃ * (b₁ * b₂ * b₃)
          = a₁ * a₂ * (a₃ * b₁) * (b₂ * b₃) := by simp only [mul_assoc]
        _ = a₁ * (a₂ * b₁) * a₃ * (b₂ * b₃) := by rw [c31]; simp only [mul_assoc]
        _ = (a₁ * b₁) * a₂ * a₃ * (b₂ * b₃) := by rw [c21]; simp only [mul_assoc]
        _ = b₁ * a₁ * a₂ * (a₃ * b₂) * b₃ := by rw [c11]; simp only [mul_assoc]
        _ = b₁ * a₁ * (a₂ * b₂) * a₃ * b₃ := by rw [c32]; simp only [mul_assoc]
        _ = b₁ * (a₁ * b₂) * a₂ * a₃ * b₃ := by rw [c22]; simp only [mul_assoc]
        _ = b₁ * b₂ * a₁ * a₂ * (a₃ * b₃) := by rw [c12]; simp only [mul_assoc]
        _ = b₁ * b₂ * a₁ * (a₂ * b₃) * a₃ := by rw [c33]; simp only [mul_assoc]
        _ = b₁ * b₂ * (a₁ * b₃) * a₂ * a₃ := by rw [c23]; simp only [mul_assoc]
        _ = b₁ * b₂ * b₃ * (a₁ * a₂ * a₃) := by rw [c13]; simp only [mul_assoc]
    · obtain ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, h0⟩ := hΦ_rep 0
      have hd0 : (Φ 0).det = 0 := by simp
      rw [h0, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul] at hd0
      have d1 := det_ne_zero_of_isIntegerPower hs hs₁
      have d2 := det_ne_zero_of_isIntegerPower ht ht₁
      have d3 := det_ne_zero_of_isIntegerPower hs hs₂
      have d4 := det_ne_zero_of_isIntegerPower ht ht₂
      have d5 := det_ne_zero_of_isIntegerPower hs hs₃
      exact absurd hd0 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero d1 d2) d3) d4) d5)

end OMA.P_mo_300238

open OMA.P_mo_300238

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := mo_300238_disproof
