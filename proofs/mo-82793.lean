import OMAStatements.S_mo_82793
import Mathlib

namespace OMA.P82793

open Matrix

variable {R : Type} [CommRing R]

def M (k : ℕ) (a b : R) (n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![(OMA.S_mo_82793.coef k n a b).1, (OMA.S_mo_82793.coef k n a b).2; 1, 0]

def Q (k : ℕ) (a b : R) (j : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | m + 1 => M k a b (j + m + 1) * Q k a b j m

theorem M_per (k : ℕ) (a b : R) (n : ℕ) : M k a b (n + k) = M k a b n := by
  simp only [M, OMA.S_mo_82793.coef, Nat.add_mod_right]

theorem Q_per (k : ℕ) (a b : R) (j : ℕ) : ∀ m, Q k a b (j + k) m = Q k a b j m
  | 0 => rfl
  | m + 1 => by
    show M k a b (j + k + m + 1) * Q k a b (j + k) m = M k a b (j + m + 1) * Q k a b j m
    rw [Q_per k a b j m, show j + k + m + 1 = (j + m + 1) + k by omega, M_per]

theorem Q_peel (k : ℕ) (a b : R) (j : ℕ) :
    ∀ m, Q k a b j (m + 1) = Q k a b (j + 1) m * M k a b (j + 1)
  | 0 => by
    show M k a b (j + 0 + 1) * 1 = 1 * M k a b (j + 1)
    simp
  | m + 1 => by
    have h := Q_peel k a b j m
    calc Q k a b j (m + 1 + 1) = M k a b (j + (m + 1) + 1) * Q k a b j (m + 1) := rfl
      _ = M k a b (j + 1 + m + 1) * (Q k a b (j + 1) m * M k a b (j + 1)) := by
        rw [h, show j + (m + 1) + 1 = j + 1 + m + 1 by omega]
      _ = Q k a b (j + 1) (m + 1) * M k a b (j + 1) := by
        rw [← mul_assoc]; rfl

theorem rot (k : ℕ) (hk : 1 ≤ k) (a b : R) (j : ℕ) :
    trace (Q k a b (j + 1) k) = trace (Q k a b j k) ∧
      det (Q k a b (j + 1) k) = det (Q k a b j k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : Q (k' + 1) a b j (k' + 1) = Q (k' + 1) a b (j + 1) k' * M (k' + 1) a b (j + 1) := Q_peel _ a b j k'
  have h2 : Q (k' + 1) a b (j + 1) (k' + 1) =
      M (k' + 1) a b (j + 1) * Q (k' + 1) a b (j + 1) k' := by
    show M (k' + 1) a b (j + 1 + k' + 1) * Q (k' + 1) a b (j + 1) k' = _
    rw [show j + 1 + k' + 1 = (j + 1) + (k' + 1) by omega, M_per]
  rw [h1, h2]
  exact ⟨Matrix.trace_mul_comm _ _, by rw [det_mul, det_mul, mul_comm]⟩

theorem rot_all (k : ℕ) (hk : 1 ≤ k) (a b : R) : ∀ j,
    trace (Q k a b j k) = trace (Q k a b 0 k) ∧ det (Q k a b j k) = det (Q k a b 0 k)
  | 0 => ⟨rfl, rfl⟩
  | j + 1 => by
    obtain ⟨t, d⟩ := rot k hk a b j
    obtain ⟨t', d'⟩ := rot_all k hk a b j
    exact ⟨t.trans t', d.trans d'⟩

def v (f : ℕ → R) (n : ℕ) : Fin 2 → R := ![f n, f (n - 1)]

theorem step (k : ℕ) (a b : R) (f : ℕ → R)
    (hf : ∀ n, 2 ≤ n → f n = (OMA.S_mo_82793.coef k n a b).1 * f (n - 1) +
      (OMA.S_mo_82793.coef k n a b).2 * f (n - 2))
    (n : ℕ) (hn : 1 ≤ n) : v f (n + 1) = M k a b (n + 1) *ᵥ v f n := by
  have h := hf (n + 1) (by omega)
  rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] at h
  ext i
  fin_cases i
  · simp [v, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
  · simp [v, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem vQ (k : ℕ) (a b : R) (f : ℕ → R)
    (hf : ∀ n, 2 ≤ n → f n = (OMA.S_mo_82793.coef k n a b).1 * f (n - 1) +
      (OMA.S_mo_82793.coef k n a b).2 * f (n - 2))
    (j : ℕ) (hj : 1 ≤ j) : ∀ m, v f (j + m) = Q k a b j m *ᵥ v f j
  | 0 => by
    show v f (j + 0) = (1 : Matrix (Fin 2) (Fin 2) R) *ᵥ v f j
    rw [Matrix.one_mulVec]; rfl
  | m + 1 => by
    rw [show j + (m + 1) = (j + m) + 1 by omega, step k a b f hf (j + m) (by omega),
      vQ k a b f hf j hj m, Matrix.mulVec_mulVec]
    rfl

theorem ch (T : Matrix (Fin 2) (Fin 2) R) : T * T = trace T • T - det T • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

end OMA.P82793

open OMA.P82793 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_82793.main := by
  intro k hk R _ a b
  refine ⟨trace (Q k a b 0 k), -det (Q k a b 0 k), ?_⟩
  intro f hf n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + k + k := ⟨n - 2 * k - 1, by omega⟩
  have e1 := vQ k a b f hf (j + 1) (by omega) k
  have e2 := vQ k a b f hf (j + 1 + k) (by omega) k
  rw [Q_per] at e2
  have key : v f (j + 1 + k + k) =
      trace (Q k a b (j + 1) k) • v f (j + 1 + k) - det (Q k a b (j + 1) k) • v f (j + 1) := by
    rw [e2, e1, Matrix.mulVec_mulVec, ch, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  obtain ⟨ht, hd⟩ := rot_all k (by omega) a b (j + 1)
  rw [ht, hd] at key
  have h0 := congrFun key 0
  simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
  rw [show j + 1 + k + k - k = j + 1 + k by omega, show j + 1 + k + k - 2 * k = j + 1 by omega, h0]
  ring
