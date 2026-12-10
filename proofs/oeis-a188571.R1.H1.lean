-- oeis-a188571.R1.H1: p = 2: the state vector is even from n = 2 on. p odd: the step matrix has det -8, a unit mod p,
-- so M^T = 1 mod p for T = its order and a(T N) = a(0) = 0 mod p.
import OMAReductions.R_oeis_a188571_R1
import Mathlib

open OMA.S_oeis_a188571

namespace OMA.P_a188571

theorem even2 (n : ℕ) : 2 ∣ (quadPow (n + 2)).1 ∧ 2 ∣ (quadPow (n + 2)).2.1 ∧
    2 ∣ (quadPow (n + 2)).2.2.1 ∧ 2 ∣ (quadPow (n + 2)).2.2.2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [show n + 1 + 2 = (n + 2) + 1 by ring]
    simp only [quadPow, quadStep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (h1.add (h2.mul_left 2)).add (h3.mul_left 3)
    · exact (h1.add h2).add (h4.mul_left 3)
    · exact (h1.add h3).add (h4.mul_left 2)
    · exact (h2.add h3).add h4

variable (p : ℕ) [Fact p.Prime]

def Mz : Matrix (Fin 4) (Fin 4) ℤ := !![1, 2, 3, 0; 1, 1, 0, 3; 1, 0, 1, 2; 0, 1, 1, 1]

def M : Matrix (Fin 4) (Fin 4) (ZMod p) := Mz.map (Int.castRingHom (ZMod p))

def vec (v : ℤ × ℤ × ℤ × ℤ) : Fin 4 → ZMod p := ![(v.1 : ZMod p), (v.2.1 : ZMod p), (v.2.2.1 : ZMod p), (v.2.2.2 : ZMod p)]

theorem vec_step (v : ℤ × ℤ × ℤ × ℤ) : vec p (quadStep v) = (M p).mulVec (vec p v) := by
  ext i
  fin_cases i <;> simp [vec, M, Mz, quadStep, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem vec_pow (n : ℕ) : vec p (quadPow n) = ((M p) ^ n).mulVec (vec p (quadPow 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show quadPow (n + 1) = quadStep (quadPow n) from rfl, vec_step, ih, Matrix.mulVec_mulVec, pow_succ']

theorem detMz : Mz.det = -8 := by
  simp [Mz, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  decide

theorem detM : (M p).det = -8 := by
  have h := RingHom.map_det (Int.castRingHom (ZMod p)) Mz
  rw [RingHom.mapMatrix_apply] at h
  rw [M, ← h, detMz]
  simp

end OMA.P_a188571

open OMA.P_a188571 in
theorem OMA.solution : OMA.R_oeis_a188571_R1.H1 := by
  intro p hp N
  by_cases h2 : p = 2
  · subst h2
    refine ⟨N + 2, by omega, ?_⟩
    exact_mod_cast (even2 N).2.1
  · have : Fact p.Prime := ⟨hp⟩
    have hdet : IsUnit (M p).det := by
      rw [detM]
      apply Ne.isUnit
      intro h
      have h8 : ((8 : ℕ) : ZMod p) = 0 := by
        have : (-8 : ZMod p) = -((8 : ℕ) : ZMod p) := by push_cast; ring
        rw [this, neg_eq_zero] at h; exact h
      rw [ZMod.natCast_eq_zero_iff] at h8
      have : p ∣ 2 ^ 3 := by norm_num; exact h8
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
      exact h2 this
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (M p)).mpr hdet
    have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
    set T := orderOf u with hT
    have hTpos : 0 < T := hfin.orderOf_pos
    have hMT : (M p) ^ T = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    refine ⟨T * N, Nat.le_mul_of_pos_left N hTpos, ?_⟩
    have hv := vec_pow p (T * N)
    rw [pow_mul, hMT, one_pow, Matrix.one_mulVec] at hv
    have h1 := congrFun hv 1
    simp [vec, quadPow] at h1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [a] using h1
