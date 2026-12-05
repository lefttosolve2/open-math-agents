import OMAStatements.S_arxiv_2502_16227
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2502.16227`: The signed Fourier objective for a circulant graph

Let `f j = (y j : ℂ)` and `b k = if k ∈ E then -1 else 1`.
By symmetry of the Fourier kernel `ZMod.stdAddChar (-(j * k))` in `j` and `k` (Fubini /
`Finset.sum_comm`), we have
`∑ j, f j * ZMod.dft b j = ∑ k, b k * ZMod.dft f k`.

Since `ZMod.dft f k = 0` for `k ∈ E` and `b k = 1` for `k ∉ E`, we have
`b k * ZMod.dft f k = ZMod.dft f k` for every `k : ZMod n`. Finally, discrete Fourier
inversion (`ZMod.dft_dft`) evaluated at `0` gives
`∑ k, ZMod.dft f k = ZMod.dft (ZMod.dft f) 0 = (n : ℂ) * f 0`.
-/

namespace OMA.S_arxiv_2502_16227.ProofAux

private lemma main_proof : ∀ (n : ℕ) [NeZero n], Odd n → ∀ (E : Finset (ZMod n)),
    0 ∉ E → (∀ k, -k ∈ E ↔ k ∈ E) →
    ∀ (y : ZMod n → ℝ), (∀ k, y k = y (-k)) → (∀ k, 0 ≤ y k) → (∑ k, y k) = 1 →
    (∀ k ∈ E, ZMod.dft (fun j => (y j : ℂ)) k = 0) →
    let b : ZMod n → ℂ := fun k => if k ∈ E then -1 else 1
    (n : ℂ) * (y 0 : ℂ) = ∑ j, (y j : ℂ) * ZMod.dft b j := by
  intro n _ _ E _ _ y _ _ _ hvanish
  dsimp only
  let f : ZMod n → ℂ := fun j => (y j : ℂ)
  let b : ZMod n → ℂ := fun k => if k ∈ E then -1 else 1
  have hinv : (n : ℂ) * f 0 = ∑ k, ZMod.dft f k := by
    have h0 := congr_fun (ZMod.dft_dft f) 0
    rw [ZMod.dft_apply_zero, neg_zero, smul_eq_mul] at h0
    exact h0.symm
  have hswap : ∑ j, f j * ZMod.dft b j = ∑ k, b k * ZMod.dft f k := by
    calc ∑ j, f j * ZMod.dft b j
        = ∑ j, f j * ∑ k, ZMod.stdAddChar (-(k * j)) * b k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [ZMod.dft_apply, smul_eq_mul]
      _ = ∑ j, ∑ k, f j * (ZMod.stdAddChar (-(k * j)) * b k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ k, ∑ j, f j * (ZMod.stdAddChar (-(k * j)) * b k) := Finset.sum_comm
      _ = ∑ k, ∑ j, b k * (ZMod.stdAddChar (-(j * k)) * f j) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm k j]
          ring
      _ = ∑ k, b k * ∑ j, ZMod.stdAddChar (-(j * k)) * f j := by
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k, b k * ZMod.dft f k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [ZMod.dft_apply, smul_eq_mul]
  have hkill : ∑ k, b k * ZMod.dft f k = ∑ k, ZMod.dft f k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ E
    · have hfk : ZMod.dft f k = 0 := hvanish k hk
      rw [hfk, mul_zero]
    · change (if k ∈ E then (-1 : ℂ) else 1) * ZMod.dft f k = ZMod.dft f k
      rw [if_neg hk, one_mul]
  exact hinv.trans (hkill.symm.trans hswap.symm)

end OMA.S_arxiv_2502_16227.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main :=
  OMA.S_arxiv_2502_16227.ProofAux.main_proof
