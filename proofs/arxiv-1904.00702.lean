import OMAStatements.S_arxiv_1904_00702
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1904.00702`: Hajós' lemma for nonzero roots of sparse polynomials

We prove by induction on `t` that every nonzero polynomial `F ∈ ℂ[X]` with `F.support.card ≤ t`
satisfies `F.rootMultiplicity z ≤ F.support.card - 1` for every nonzero `z ∈ ℂ`.

If `z` is not a root of `F`, the multiplicity is `0`. Otherwise, let `k` be the least exponent in
`F.support`, and factor `F = X ^ k * G` so that `G.coeff 0 ≠ 0`, `G.support.card ≤ F.support.card`,
and `G` has the same root multiplicity at `z ≠ 0` as `F`. Since `G(z) = 0` and `G(0) ≠ 0`, the
derivative `G'` is nonzero in characteristic zero, satisfies `G'.support.card ≤ G.support.card - 1`
(the constant term drops out), and has `G'.rootMultiplicity z = G.rootMultiplicity z - 1`.
Applying the induction hypothesis to `G'` yields the bound.
-/

namespace OMA.Sub6B55_HajosLemma

open Polynomial

private lemma hajos_aux : ∀ t : ℕ, ∀ (F : ℂ[X]) (z : ℂ),
    F ≠ 0 → z ≠ 0 → F.support.card ≤ t → F.rootMultiplicity z ≤ F.support.card - 1 := by
  intro t
  induction t with
  | zero =>
    intro F _ hF _ hcard
    exfalso
    exact hF (Polynomial.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)))
  | succ t ih =>
    intro F z hF hz hcard
    by_cases hroot : F.IsRoot z
    · have hsupp_ne : F.support.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp hF)
      let k : ℕ := F.support.min' hsupp_ne
      have hk_mem : k ∈ F.support := Finset.min'_mem F.support hsupp_ne
      let G : ℂ[X] := ∑ i ∈ F.support, Polynomial.C (F.coeff i) * Polynomial.X ^ (i - k)
      have hFG : Polynomial.X ^ k * G = F := by
        calc Polynomial.X ^ k * G
            = ∑ i ∈ F.support,
                Polynomial.X ^ k * (Polynomial.C (F.coeff i) * Polynomial.X ^ (i - k)) := by
              rw [Finset.mul_sum]
          _ = ∑ i ∈ F.support, Polynomial.C (F.coeff i) * Polynomial.X ^ i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hki : k ≤ i := Finset.min'_le F.support i hi
              rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hki]
          _ = F := (Polynomial.as_sum_support_C_mul_X_pow F).symm
      have hG0 : G.coeff 0 ≠ 0 := by
        have hcoeff : G.coeff 0 = F.coeff k := by
          have h := Polynomial.coeff_X_pow_mul G k 0
          rw [hFG, zero_add] at h
          exact h.symm
        rw [hcoeff]
        exact Polynomial.mem_support_iff.mp hk_mem
      have hGcard : G.support.card ≤ F.support.card := by
        have hsub : G.support.image (· + k) ⊆ F.support := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨d, hd, rfl⟩
          rw [Polynomial.mem_support_iff] at hd ⊢
          have h := Polynomial.coeff_X_pow_mul G k d
          rw [hFG] at h
          rw [h]
          exact hd
        calc G.support.card
            = (G.support.image (· + k)).card :=
              (Finset.card_image_of_injective G.support (fun _ _ h => Nat.add_right_cancel h)).symm
          _ ≤ F.support.card := Finset.card_le_card hsub
      have hrm_eq : F.rootMultiplicity z = G.rootMultiplicity z := by
        have hXk_not_root : ¬ (Polynomial.X ^ k : ℂ[X]).IsRoot z := by
          rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X]
          exact pow_ne_zero k hz
        rw [← hFG, Polynomial.rootMultiplicity_mul (by rw [hFG]; exact hF),
          Polynomial.rootMultiplicity_eq_zero hXk_not_root, zero_add]
      have hG_root : G.IsRoot z := by
        have h0 : (Polynomial.X ^ k * G).eval z = 0 := by
          rw [hFG]
          exact hroot
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k hz)
      have hG'_ne : Polynomial.derivative G ≠ 0 := by
        intro hd0
        have hcoeff_succ : ∀ j : ℕ, G.coeff (j + 1) = 0 := by
          intro j
          have h1 : (Polynomial.derivative G).coeff j = 0 := by
            rw [hd0, Polynomial.coeff_zero]
          rw [Polynomial.coeff_derivative] at h1
          have hne : (j : ℂ) + 1 ≠ 0 := by
            rw [← Nat.cast_one, ← Nat.cast_add]
            exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          exact (mul_eq_zero.mp h1).resolve_right hne
        have hGC : G = Polynomial.C (G.coeff 0) := by
          ext d
          cases d with
          | zero => rw [Polynomial.coeff_C_zero]
          | succ j => rw [Polynomial.coeff_C_succ, hcoeff_succ j]
        have h0 : G.eval z = 0 := hG_root
        rw [hGC, Polynomial.eval_C] at h0
        exact hG0 h0
      have hG'card : (Polynomial.derivative G).support.card ≤ G.support.card - 1 := by
        have hsub' : (Polynomial.derivative G).support.image (· + 1) ⊆ G.support.erase 0 := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨d, hd, rfl⟩
          rw [Finset.mem_erase, Polynomial.mem_support_iff]
          refine ⟨Nat.succ_ne_zero d, ?_⟩
          rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hd
          exact left_ne_zero_of_mul hd
        have h0mem : 0 ∈ G.support := Polynomial.mem_support_iff.mpr hG0
        calc (Polynomial.derivative G).support.card
            = ((Polynomial.derivative G).support.image (· + 1)).card :=
              (Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)).symm
          _ ≤ (G.support.erase 0).card := Finset.card_le_card hsub'
          _ = G.support.card - 1 := Finset.card_erase_of_mem h0mem
      have hih := ih (Polynomial.derivative G) z hG'_ne hz (by omega)
      have hderiv_rm := Polynomial.derivative_rootMultiplicity_of_root hG_root
      have hG'_pos : 0 < (Polynomial.derivative G).support.card :=
        Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp hG'_ne))
      omega
    · rw [Polynomial.rootMultiplicity_eq_zero hroot]
      exact Nat.zero_le _

private lemma main_proof : ∀ (F : ℂ[X]) (z : ℂ), F ≠ 0 → z ≠ 0 → F.IsRoot z →
    F.rootMultiplicity z ≤ F.support.card - 1 := by
  intro F z hF hz _
  exact hajos_aux F.support.card F z hF hz le_rfl

end OMA.Sub6B55_HajosLemma

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main :=
  OMA.Sub6B55_HajosLemma.main_proof
