import OMAReductions.R_Erdos114_erdos_114_R3
import Mathlib

/-!
# Proof of Erdos114.erdos_114.R3.H1

Proves translation invariance of `Erdos114.lemniscateLength`, Tschirnhaus centering
(`q.coeff (n - 1) = 0`), and the degree-1 case `n = 1`:

1. **Translation invariance (`lemniscateLength_comp_add`)**: For any `p : ℂ[X]` and `a : ℂ`,
   `lemniscate (p.comp (X + C a)) = (· - a) '' lemniscate p`. Since `z ↦ z - a` and `z ↦ z + a`
   are 1-Lipschitz (`LipschitzWith 1`), applying `LipschitzWith.hausdorffMeasure_image_le` in
   both directions yields `lemniscateLength (p.comp (X + C a)) = lemniscateLength p`.
2. **Tschirnhaus centering**: Writing `p = X^n + C (p.coeff (n - 1)) * X^(n - 1) + r` with
   `r.natDegree ≤ n - 2` (or directly computing `(p.comp (X + C a)).coeff (n - 1)` via
   `Polynomial.coeff_comp` / `Finset.sum` over `i ≤ n`), we get
   `(p.comp (X + C a)).coeff (n - 1) = p.coeff (n - 1) + n * a`.
   Choosing `a = -p.coeff (n - 1) / (n : ℂ)` zeroes the `(n - 1)`-th coefficient while
   preserving monicity, `natDegree = n`, and `lemniscateLength`.
3. **Degree 1**: Any monic degree-1 polynomial `p` equals `X + C (p.coeff 0)`, so
   `p = (X ^ 1 - 1).comp (X + C (p.coeff 0 + 1))`, giving `lemniscateLength p = lemniscateLength (X^1 - 1)`.
-/

open Polynomial MeasureTheory Erdos114 Finset

namespace OMA.P_Erdos114_erdos_114_R3_H1

private lemma lemniscate_comp_add (p : ℂ[X]) (a : ℂ) :
    lemniscate (p.comp (X + C a)) = (fun z : ℂ => z - a) '' lemniscate p := by
  ext z
  simp only [lemniscate, Set.mem_setOf_eq, Set.mem_image, eval_comp, eval_add, eval_X, eval_C]
  constructor
  · intro hz
    exact ⟨z + a, hz, add_sub_cancel_right z a⟩
  · rintro ⟨w, hw, rfl⟩
    simpa [sub_add_cancel] using hw

private lemma lemniscateLength_comp_add (p : ℂ[X]) (a : ℂ) :
    lemniscateLength (p.comp (X + C a)) = lemniscateLength p := by
  unfold lemniscateLength
  have h1 : LipschitzWith 1 (fun z : ℂ => z - a) := by
    intro x y
    simp [edist_eq_enorm_sub, sub_sub_sub_cancel_right]
  have h2 : LipschitzWith 1 (fun z : ℂ => z + a) := by
    intro x y
    simp [edist_eq_enorm_sub, add_sub_add_right_eq_sub]
  have hle1 : μH[1] (lemniscate (p.comp (X + C a))) ≤ μH[1] (lemniscate p) := by
    rw [lemniscate_comp_add]
    simpa using h1.hausdorffMeasure_image_le zero_le_one (lemniscate p)
  have hle2 : μH[1] (lemniscate p) ≤ μH[1] (lemniscate (p.comp (X + C a))) := by
    have himg : lemniscate p = (fun z : ℂ => z + a) '' lemniscate (p.comp (X + C a)) := by
      rw [lemniscate_comp_add, ← Set.image_comp]
      have hcomp : ((fun z : ℂ => z + a) ∘ (fun z : ℂ => z - a)) = id := by
        ext z; simp
      rw [hcomp, Set.image_id]
    rw [himg]
    simpa using h2.hausdorffMeasure_image_le zero_le_one (lemniscate (p.comp (X + C a)))
  exact le_antisymm hle1 hle2

private lemma monic_comp_add {p : ℂ[X]} (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  have hXa : (X + C a : ℂ[X]).Monic := monic_X_add_C a
  exact hp.comp hXa (by simp [hXa.leadingCoeff])

private lemma natDegree_comp_add (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

private lemma coeff_pred_X_add_C_pow {k : ℕ} (hk : 1 ≤ k) (a : ℂ) :
    ((X + C a : ℂ[X]) ^ k).coeff (k - 1) = (k : ℂ) * a := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [add_pow]
    simp only [finset_sum_coeff]
    have hterm : ∀ j ∈ Finset.range (m + 2),
        (X ^ j * C a ^ (m + 1 - j) * ((m + 1).choose j : ℂ[X])).coeff m =
          if j = m then ((m + 1 : ℕ) : ℂ) * a else 0 := by
      intro j hj
      have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ j), coeff_C_mul_X_pow]
      by_cases hjm : j = m
      · subst hjm
        simp only [↓reduceIte, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
        ring
      · have hne : m ≠ j := Ne.symm hjm
        simp [hjm, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp

private lemma coeff_pred_comp_add {n : ℕ} {p : ℂ[X]} (hn : 1 ≤ n) (hp : p.Monic)
    (hdeg : p.natDegree = n) (a : ℂ) :
    (p.comp (X + C a)).coeff (n - 1) = p.coeff (n - 1) + (n : ℂ) * a := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hdeg]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
    Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
  have hrest : ∑ i ∈ Finset.range (n - 1), p.coeff i * ((X + C a : ℂ[X]) ^ i).coeff (n - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < n - 1 := Finset.mem_range.mp hi
    have hdeg_lt : ((X + C a : ℂ[X]) ^ i).natDegree < n - 1 := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]; exact hi_lt
    rw [coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
  have hsub : n - 1 + 1 = n := by omega
  have hcoeff_n : p.coeff n = 1 := by rw [← hdeg]; exact hp.leadingCoeff
  have hlead_pred : ((X + C a : ℂ[X]) ^ (n - 1)).coeff (n - 1) = 1 := by
    have hmon : ((X + C a : ℂ[X]) ^ (n - 1)).Monic := (monic_X_add_C a).pow (n - 1)
    have hdg : ((X + C a : ℂ[X]) ^ (n - 1)).natDegree = n - 1 := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    have hlc : ((X + C a : ℂ[X]) ^ (n - 1)).coeff ((X + C a : ℂ[X]) ^ (n - 1)).natDegree = 1 :=
      hmon.leadingCoeff
    rwa [hdg] at hlc
  have hpred_n : ((X + C a : ℂ[X]) ^ n).coeff (n - 1) = (n : ℂ) * a :=
    coeff_pred_X_add_C_pow hn a
  have hsum_split :
      (∑ i ∈ Finset.range (n + 1), p.coeff i * ((X + C a : ℂ[X]) ^ i).coeff (n - 1)) =
      (∑ i ∈ Finset.range (n - 1), p.coeff i * ((X + C a : ℂ[X]) ^ i).coeff (n - 1)) +
        p.coeff (n - 1) * ((X + C a : ℂ[X]) ^ (n - 1)).coeff (n - 1) +
        p.coeff n * ((X + C a : ℂ[X]) ^ n).coeff (n - 1) := by
    have h1 : n + 1 = (n - 1 + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, hsub]
  rw [hsum_split, hrest, hlead_pred, hcoeff_n, hpred_n]
  ring

end OMA.P_Erdos114_erdos_114_R3_H1

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R3.H1 := by
  unfold OMA.R_Erdos114_erdos_114_R3.H1
  constructor
  · intro n p hn hp hdeg
    let a : ℂ := -p.coeff (n - 1) / (n : ℂ)
    let q : ℂ[X] := p.comp (X + C a)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨q,
      OMA.P_Erdos114_erdos_114_R3_H1.monic_comp_add hp a,
      (OMA.P_Erdos114_erdos_114_R3_H1.natDegree_comp_add p a).trans hdeg,
      ?_,
      OMA.P_Erdos114_erdos_114_R3_H1.lemniscateLength_comp_add p a⟩
    dsimp only [q]
    rw [OMA.P_Erdos114_erdos_114_R3_H1.coeff_pred_comp_add hn hp hdeg a]
    dsimp only [a]
    field_simp [hn_ne]
    ring
  · intro p hp hdeg
    have hp_eq : p = (X ^ 1 - 1 : ℂ[X]).comp (X + C (p.coeff 0 + 1)) := by
      have hc1 : p.coeff 1 = 1 := by rw [← hdeg]; exact hp.leadingCoeff
      have h1 : p = X + C (p.coeff 0) := by
        have h := eq_X_add_C_of_natDegree_le_one hdeg.le
        rw [hc1, C_1, one_mul] at h
        exact h
      calc p = X + C (p.coeff 0) := h1
        _ = (X + (C (p.coeff 0) + 1)) - 1 := by ring
        _ = (X ^ 1 - 1 : ℂ[X]).comp (X + C (p.coeff 0 + 1)) := by
          simp only [sub_comp, pow_one, X_comp, one_comp, map_add, map_one]
    rw [hp_eq]
    exact OMA.P_Erdos114_erdos_114_R3_H1.lemniscateLength_comp_add (X ^ 1 - 1) (p.coeff 0 + 1)
