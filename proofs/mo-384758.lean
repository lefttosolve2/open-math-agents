import OMAStatements.S_mo_384758
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-384758`: Zariski closure fails to commute with intersection on `𝔸²(ℂ)`

We show that the origin `0 : Fin 2 → ℂ` belongs to `zcl (Z₁ \ Y) ∩ zcl (Z₂ \ Y)` but not to
`zcl ((Z₁ ∩ Z₂) \ Y)`.

* If `f : MvPolynomial (Fin 2) ℂ` vanishes on `Z₁ \ Y = {p | p 0 = 0 ∧ p 1 ≠ 0}`, then the
  univariate polynomial `g = f.eval₂ Polynomial.C ![0, Polynomial.X]` vanishes at every nonzero
  complex number (in particular at every positive natural number), so `g = 0` by
  `Polynomial.eq_zero_of_infinite_isRoot`, and therefore `MvPolynomial.eval 0 f = g.eval 0 = 0`.
* By the same argument with `![Polynomial.X, Polynomial.X]`, every polynomial vanishing on
  `Z₂ \ Y = {p | p 0 = p 1 ∧ p 1 ≠ 0}` also vanishes at `0`.
* On the other hand, `(Z₁ ∩ Z₂) \ Y` is empty, so the constant polynomial `1` vanishes vacuously
  on `(Z₁ ∩ Z₂) \ Y` while evaluating to `1 ≠ 0` at `0`; hence `0 ∉ zcl ((Z₁ ∩ Z₂) \ Y)`.
-/

open OMA.S_mo_384758

private lemma eval_poly_mv (p : MvPolynomial (Fin 2) ℂ) (v : Fin 2 → Polynomial ℂ) (c : ℂ) :
    (p.eval₂ Polynomial.C v).eval c = MvPolynomial.eval (fun i => (v i).eval c) p := by
  have hcomp : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id ℂ := by
    ext z
    simp
  have h := MvPolynomial.hom_eval₂ p Polynomial.C (Polynomial.evalRingHom c) v
  rw [hcomp] at h
  exact h

private lemma eval_zero_of_forall_ne_zero (g : Polynomial ℂ) (hg : ∀ c : ℂ, c ≠ 0 → g.eval c = 0) :
    g.eval 0 = 0 := by
  have hinf : Set.Infinite {c : ℂ | g.IsRoot c} := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ)) ?_ ?_
    · intro a b hab
      have h' : a + 1 = b + 1 := Nat.cast_injective hab
      omega
    · intro n
      exact hg ((n + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [Polynomial.eq_zero_of_infinite_isRoot g hinf, Polynomial.eval_zero]

private lemma zero_mem_zcl_Z1_sdiff_Y : (0 : Fin 2 → ℂ) ∈ zcl (Z₁ \ Y) := by
  intro f hf
  let v : Fin 2 → Polynomial ℂ := ![0, Polynomial.X]
  have hv0 : (fun i => (v i).eval 0) = (0 : Fin 2 → ℂ) := by
    ext i
    fin_cases i
    · change (v 0).eval 0 = 0
      simp [v]
    · change (v 1).eval 0 = 0
      simp [v]
  rw [← hv0, ← eval_poly_mv f v 0]
  refine eval_zero_of_forall_ne_zero (f.eval₂ Polynomial.C v) fun c hc => ?_
  rw [eval_poly_mv]
  refine hf (fun i => (v i).eval c) ⟨?_, ?_⟩
  · change (v 0).eval c = 0
    simp [v]
  · change (v 1).eval c ≠ 0
    simpa [v] using hc

private lemma zero_mem_zcl_Z2_sdiff_Y : (0 : Fin 2 → ℂ) ∈ zcl (Z₂ \ Y) := by
  intro f hf
  let v : Fin 2 → Polynomial ℂ := ![Polynomial.X, Polynomial.X]
  have hv0 : (fun i => (v i).eval 0) = (0 : Fin 2 → ℂ) := by
    ext i
    fin_cases i
    · change (v 0).eval 0 = 0
      simp [v]
    · change (v 1).eval 0 = 0
      simp [v]
  rw [← hv0, ← eval_poly_mv f v 0]
  refine eval_zero_of_forall_ne_zero (f.eval₂ Polynomial.C v) fun c hc => ?_
  rw [eval_poly_mv]
  refine hf (fun i => (v i).eval c) ⟨?_, ?_⟩
  · change (v 0).eval c = (v 1).eval c
    simp [v]
  · change (v 1).eval c ≠ 0
    simpa [v] using hc

private lemma zero_notMem_zcl_inter : (0 : Fin 2 → ℂ) ∉ zcl ((Z₁ ∩ Z₂) \ Y) := by
  intro h0
  have h1 := h0 (1 : MvPolynomial (Fin 2) ℂ) fun s hs => by
    exfalso
    exact hs.2 (hs.1.2.symm.trans hs.1.1)
  rw [map_one] at h1
  exact one_ne_zero h1

theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  intro heq
  have hmem : (0 : Fin 2 → ℂ) ∈ zcl (Z₁ \ Y) ∩ zcl (Z₂ \ Y) :=
    ⟨zero_mem_zcl_Z1_sdiff_Y, zero_mem_zcl_Z2_sdiff_Y⟩
  rw [heq] at hmem
  exact zero_notMem_zcl_inter hmem
