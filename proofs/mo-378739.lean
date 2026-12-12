import OMAStatements.S_mo_378739
import Mathlib
-- Credit: @pankajarm
-- Counterexample: the Hessian determinant q00 q11 - q01^2 (a null Lagrangian) in two base
-- variables and one field: its Euler expression vanishes identically, but GMS (1) fails.

open OMA.S_mo_378739
open scoped ContDiff

namespace X176w1B

theorem ld_affine {E : Type} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (z v : E) (K : ℝ)
    (h : ∀ t : ℝ, f (z + t • v) = f z + t * K) : lineDeriv ℝ f z v = K := by
  unfold lineDeriv
  rw [show (fun t : ℝ => f (z + t • v)) = fun t => f z + t * K from funext h]
  have := ((hasDerivAt_id (0 : ℝ)).mul_const K).const_add (f z)
  apply HasDerivAt.deriv
  convert this using 1
  · funext t; simp
  · simp

theorem ld_quad {E : Type} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (z v : E) (K M : ℝ)
    (h : ∀ t : ℝ, f (z + t • v) = f z + t * K + t ^ 2 * M) : lineDeriv ℝ f z v = K := by
  unfold lineDeriv
  rw [show (fun t : ℝ => f (z + t • v)) = fun t => f z + t * K + t ^ 2 * M from funext h]
  have := (((hasDerivAt_id (0 : ℝ)).mul_const K).const_add (f z)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const M)
  apply HasDerivAt.deriv
  convert this using 1
  · funext t; simp
  · simp

abbrev P00 : Sym (Fin 2) 2 := pairIndex 0 0
abbrev P11 : Sym (Fin 2) 2 := pairIndex 1 1
abbrev P01 : Sym (Fin 2) 2 := pairIndex 0 1

theorem p10 : pairIndex (1 : Fin 2) 0 = P01 := by decide
theorem n1 : P00 ≠ P11 := by decide
theorem n2 : P00 ≠ P01 := by decide
theorem n3 : P11 ≠ P01 := by decide
theorem n1' : P11 ≠ P00 := by decide
theorem n2' : P01 ≠ P00 := by decide
theorem n3' : P01 ≠ P11 := by decide

theorem msA : Sym.cons (0 : Fin 2) (Sym.cons 0 P11) = Sym.cons 1 (Sym.cons 1 P00) := by decide
theorem msB : Sym.cons (0 : Fin 2) (Sym.cons 1 P01) = Sym.cons 0 (Sym.cons 0 P11) := by decide
theorem msC : Sym.cons (1 : Fin 2) (Sym.cons 0 P01) = Sym.cons 0 (Sym.cons 0 P11) := by decide

noncomputable def Lag (z : Jet2 2 1) : ℝ := z.2 0 P00 * z.2 0 P11 - z.2 0 P01 ^ 2

theorem lag_ld (z v : Jet2 2 1) :
    lineDeriv ℝ Lag z v = z.2 0 P00 * v.2 0 P11 + v.2 0 P00 * z.2 0 P11
      - 2 * z.2 0 P01 * v.2 0 P01 := by
  apply ld_quad _ _ _ _ (v.2 0 P00 * v.2 0 P11 - v.2 0 P01 ^ 2)
  intro t
  simp only [Lag, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem lin_ld (P : Sym (Fin 2) 2) (z v : Jet2 2 1) :
    lineDeriv ℝ (fun z : Jet2 2 1 => z.2 0 P) z v = v.2 0 P := by
  apply ld_affine
  intro t
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem q00 : partialQ 0 0 0 Lag = fun z => z.2 0 P11 := by
  funext z
  unfold partialQ
  rw [lag_ld]
  simp [Pi.single_apply, n1, n2, n1', n2']

theorem q11 : partialQ 0 1 1 Lag = fun z => z.2 0 P00 := by
  funext z
  unfold partialQ
  rw [lag_ld]
  simp [Pi.single_apply, n1, n3, n1', n3']

theorem q01 : partialQ 0 0 1 Lag = fun z => - z.2 0 P01 := by
  funext z
  unfold partialQ
  rw [lag_ld]
  simp [Pi.single_apply, n2, n3, n2', n3']
  ring

theorem q10 : partialQ 0 1 0 Lag = fun z => - z.2 0 P01 := by
  funext z
  unfold partialQ
  rw [lag_ld, p10]
  simp [Pi.single_apply, n2, n3, n2', n3']
  ring

theorem t2 (c : ℝ) (j : Fin 2) (P : Sym (Fin 2) 2) :
    total2 j (fun z : Jet2 2 1 => c * z.2 0 P) = fun z => c * z.2 0 (Sym.cons j P) := by
  funext z
  unfold total2
  apply ld_affine
  intro t
  simp only [totalDirection, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem t3 (c : ℝ) (i : Fin 2) (Q : Sym (Fin 2) 3) (z : Jet4 2 1) :
    total3 i (fun z : Jet3 2 1 => c * z.2 0 Q) z = c * z.2 0 (Sym.cons i Q) := by
  unfold total3
  apply ld_affine
  intro t
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pY (z : Jet2 2 1) : partialY 0 Lag z = 0 := by
  unfold partialY
  apply ld_affine
  intro t
  simp [Lag]

theorem pP (i : Fin 2) : partialP 0 i Lag = fun _ => 0 := by
  funext z
  unfold partialP
  apply ld_affine
  intro t
  simp [Lag]

theorem euler_zero (z : Jet4 2 1) : euler Lag 0 z = 0 := by
  unfold euler
  rw [pY]
  have h0 : ∀ i : Fin 2, total2 i (partialP 0 i Lag) z.1 = 0 := by
    intro i
    rw [pP]
    unfold total2
    apply ld_affine
    intro t; simp
  simp only [h0, Finset.sum_const_zero, Fin.sum_univ_two]
  rw [show partialQ 0 0 0 Lag = fun z => 1 * z.2 0 P11 by rw [q00]; simp,
    show partialQ 0 1 1 Lag = fun z => 1 * z.2 0 P00 by rw [q11]; simp,
    show partialQ 0 0 1 Lag = fun z => (-1) * z.2 0 P01 by rw [q01]; simp,
    show partialQ 0 1 0 Lag = fun z => (-1) * z.2 0 P01 by rw [q10]; simp]
  simp only [t2, t3]
  rw [msB, msC, msA]
  ring

theorem lag_smooth : ContDiff ℝ ∞ Lag := by
  unfold Lag
  fun_prop

end X176w1B

open X176w1B in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378739.main) := by
  intro h
  have hG := (h 2 1 Set.univ isOpen_univ Lag lag_smooth.contDiffOn).mp (by
    intro z _ σ r r' s s'
    have hσ : σ = 0 := Subsingleton.elim _ _
    subst hσ
    rw [euler_zero, euler_zero])
  have := (hG 0 (by simp [jetDomain]) 0 0).1 0 0 1 1
  rw [q11] at this
  unfold partialQ at this
  rw [lin_ld] at this
  simp at this
