import OMAStatements.S_mo_423923
import Mathlib

/-!
Counterexample: b = 0, σ = 1, u (t, x) = x, v (t, x) = x ^ 2 + t. Both PDEs hold
(u_t = 0 = u_xx / 2 and v_t = 1 = v_xx / 2), but at (1, 1) the left side of the claimed
identity equals 1 + 0 - (-1) = 2.
-/

open OMA.S_mo_423923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423923.main) := by
  intro h
  have hBD : ∀ c : ℝ, BD (fun _ => c) := by
    intro c n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨‖c‖, fun p => ?_⟩
      rw [norm_iteratedFDeriv_zero]
    · refine ⟨0, fun p => ?_⟩
      rw [iteratedFDeriv_const_of_ne hn.ne']
      simp
  have hin : ∀ a c : ℝ, dx (fun q : ℝ × ℝ => (1 : ℝ) ^ 2 * q.2) a c = 1 := by
    intro a c
    simp [dx]
  have hdxv : ∀ a c : ℝ, dx (fun p : ℝ × ℝ => p.2 ^ 2 + p.1) a c = 2 * c := by
    intro a c
    exact ((hasDerivAt_pow 2 c).add_const a).deriv.trans (by norm_num)
  have hdt : ∀ a c : ℝ, dt (fun p : ℝ × ℝ => p.2 ^ 2 + p.1) a c = 1 :=
    fun a c => ((hasDerivAt_id' a).const_add (c ^ 2)).deriv
  have hdx2 : ∀ a c : ℝ, dx (fun p : ℝ × ℝ => 2 * p.2) a c = 2 :=
    fun _ c => ((hasDerivAt_id' c).const_mul 2).deriv.trans (mul_one 2)
  have c1 : dt (fun p : ℝ × ℝ => p.2 * (p.2 ^ 2 + p.1)) 1 1 = 1 :=
    (((hasDerivAt_id' (1 : ℝ)).const_add (1 ^ 2)).const_mul 1).deriv.trans (mul_one 1)
  have c2 : dx (fun p : ℝ × ℝ => 0 * p.2 * (p.2 ^ 2 + p.1)) 1 1 = 0 := by
    simp [dx]
  have c3 : dx (fun p : ℝ × ℝ => 1 * (p.2 ^ 2 + p.1) / 2 - 1 ^ 2 * p.2 * (2 * p.2) / 2) 1 1
      = -1 := by
    show deriv (fun y : ℝ => 1 * (y ^ 2 + 1) / 2 - 1 ^ 2 * y * (2 * y) / 2) 1 = -1
    rw [show (fun y : ℝ => 1 * (y ^ 2 + 1) / 2 - 1 ^ 2 * y * (2 * y) / 2)
      = fun y => (1 - y ^ 2) / 2 from funext fun y => by ring]
    exact (((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).div_const 2).deriv.trans (by norm_num)
  have key := h (fun _ => 0) (fun _ => 1) (fun p => p.2) (fun p => p.2 ^ 2 + p.1)
    (fun x => x) (fun x => x ^ 2) contDiff_const contDiff_const (hBD 0) (hBD 1)
    ⟨1, one_pos, fun _ => le_refl 1⟩ contDiff_snd ((contDiff_snd.pow 2).add contDiff_fst)
    (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl)
    (by
      intro t x _ _
      simp only [hin]
      simp [dt, dx])
    (by
      intro t x _
      simp only [hdxv]
      rw [hdt t x, hdx2 t x]
      norm_num)
    1 1 one_pos one_pos
  simp only [hin, hdxv] at key
  rw [c1, c2, c3] at key
  norm_num at key
