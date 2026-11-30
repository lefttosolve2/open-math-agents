import OMAStatements.S_mo_32775
import Mathlib

open Polynomial OMA.S_mo_32775

namespace OMA_mo_32775

theorem gz (q : ℂ) : ∀ n j : ℕ, n < j → gaussian q n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp [gaussian]
  | succ n ih =>
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [gaussian]
    rw [ih j' (by omega), ih (j' + 1) (by omega)]
    simp

noncomputable def B (s q : ℂ) : Module.End ℂ (Polynomial ℂ) :=
  LinearMap.mulLeft ℂ X + s • ((aeval (C q * X)).toLinearMap - LinearMap.id)

theorem T_apply (s q : ℂ) (f : Polynomial ℂ) :
    (B s q + algebraMap ℂ (Module.End ℂ (Polynomial ℂ)) s) f = X * f + C s * f.comp (C q * X) := by
  simp only [B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
    Module.algebraMap_end_apply, smul_eq_C_mul, ← comp_eq_aeval]
  ring

theorem main_coeff (s q : ℂ) (n : ℕ) : ∀ j,
    (((B s q + algebraMap ℂ (Module.End ℂ (Polynomial ℂ)) s) ^ n) 1).coeff j =
      gaussian q n j * s ^ (n - j) := by
  induction n with
  | zero =>
    intro j
    rcases j with _ | j
    · simp [gaussian]
    · simp [gaussian, coeff_one]
  | succ n ih =>
    intro j
    rw [pow_succ', Module.End.mul_apply, T_apply]
    rcases j with _ | k
    · simp [coeff_C_mul, ih 0, gaussian, pow_succ]
      ring
    · rw [coeff_add, coeff_X_mul, coeff_C_mul, comp_C_mul_X_coeff, ih k, ih (k + 1)]
      simp only [gaussian]
      rcases lt_or_ge k n with h | h
      · rw [show n + 1 - (k + 1) = n - k by omega, show n - k = (n - (k + 1)) + 1 by omega]
        ring
      · rw [gz q n (k + 1) (by omega)]
        simp

end OMA_mo_32775

open OMA_mo_32775 in
theorem OMA.solution : type_of% @OMA.S_mo_32775.main := by
  intro s
  refine ⟨fun n => (X + C s) ^ n, B s, fun n => rfl, fun f => ?_, fun q n j => ?_⟩
  · simp [B]
  · have : aeval (B s q) ((X + C s) ^ n) = (B s q + algebraMap ℂ (Module.End ℂ (Polynomial ℂ)) s) ^ n := by
      simp [map_pow, aeval_X, aeval_C]
    rw [this]
    exact main_coeff s q n j
