import OMAStatements.S_mo_483663
import Mathlib

open Quaternion

namespace OMAPf

noncomputable def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
noncomputable def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

@[simp] lemma qi_re : qi.re = 0 := rfl
@[simp] lemma qi_imI : qi.imI = 1 := rfl
@[simp] lemma qi_imJ : qi.imJ = 0 := rfl
@[simp] lemma qi_imK : qi.imK = 0 := rfl
@[simp] lemma qk_re : qk.re = 0 := rfl
@[simp] lemma qk_imI : qk.imI = 0 := rfl
@[simp] lemma qk_imJ : qk.imJ = 0 := rfl
@[simp] lemma qk_imK : qk.imK = 1 := rfl

lemma qi_sq : qi * qi = -1 := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

lemma qk_sq : qk * qk = -1 := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

lemma qikqi : qi * qk * qi = qk := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

lemma qk_inv : qk⁻¹ = -qk := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg, qk_sq, neg_neg]

lemma qk_ne : qk ≠ 0 := by
  intro h
  have h' := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp at h'

lemma base1 : (1 : ℍ[ℝ]) = 1 * 1⁻¹ * 1 := by simp

lemma base2 : (1 : ℍ[ℝ]) = qi * 1⁻¹ * -qi := by
  rw [inv_one, mul_one, mul_neg, qi_sq, neg_neg]

lemma base3 : qk = 1 * qk⁻¹ * -1 := by
  rw [qk_inv, one_mul, mul_neg, mul_one, neg_neg]

lemma base4 : qk = qi * qk⁻¹ * -qi := by
  rw [qk_inv, mul_neg, mul_neg, neg_mul, neg_neg, qikqi]

noncomputable def pt (s : ℝ) (x0 x1 x2 : ℍ[ℝ]) : Fin 3 → ℍ[ℝ] := ![s • x0, x1, s⁻¹ • x2]

lemma pt_one_ne (s : ℝ) (x0 x1 x2 : ℍ[ℝ]) (h : x1 ≠ 0) : pt s x0 x1 x2 1 ≠ 0 := by
  simpa [pt] using h

lemma memS (x0 x1 x2 : ℍ[ℝ]) (s : ℝ) (hs : s ≠ 0) (h : x1 = x0 * x1⁻¹ * x2) :
    pt s x0 x1 x2 1 = pt s x0 x1 x2 0 * (pt s x0 x1 x2 1)⁻¹ * pt s x0 x1 x2 2 := by
  show x1 = (s • x0) * x1⁻¹ * (s⁻¹ • x2)
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hs, one_smul,
    ← h]

noncomputable def mid (f : (Fin 3 → ℍ[ℝ]) → ℍ[ℝ]) (x0 x1 x2 : ℍ[ℝ]) : ℍ[ℝ] :=
  (17/18 : ℝ) • (f (pt 1 x0 x1 x2) + f (pt (-1) x0 x1 x2)) -
    (2/9 : ℝ) • (f (pt 2 x0 x1 x2) + f (pt (-2) x0 x1 x2) + f (pt (1/2) x0 x1 x2) +
      f (pt (-1/2) x0 x1 x2))

lemma mid_zero (f : (Fin 3 → ℍ[ℝ]) → ℍ[ℝ]) (x0 x1 x2 : ℍ[ℝ])
    (h : ∀ s : ℝ, s ≠ 0 → f (pt s x0 x1 x2) = 0) : mid f x0 x1 x2 = 0 := by
  unfold mid
  rw [h 1 one_ne_zero, h (-1) (by norm_num), h 2 (by norm_num), h (-2) (by norm_num),
    h (1/2) (by norm_num), h (-1/2) (by norm_num)]
  simp

lemma mid_sum {n : ℕ} (g : Fin n → (Fin 3 → ℍ[ℝ]) → ℍ[ℝ]) (x0 x1 x2 : ℍ[ℝ]) :
    mid (fun x => ∑ t, g t x) x0 x1 x2 = ∑ t, mid (g t) x0 x1 x2 := by
  simp only [mid, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib]

noncomputable def termf (p q : Fin 3) (a b c : ℍ[ℝ]) (x : Fin 3 → ℍ[ℝ]) : ℍ[ℝ] :=
  a * x p * b * x q * c

lemma term_id (p q : Fin 3) (a b c : ℍ[ℝ]) :
    (2 : ℝ) • termf p q a b c ![0, 1, 0] =
      mid (termf p q a b c) 1 1 1 + mid (termf p q a b c) qi 1 (-qi) +
        mid (termf p q a b c) 1 qk (-1) - mid (termf p q a b c) qi qk (-qi) := by
  fin_cases p <;> fin_cases q <;>
    simp [termf, mid, pt, smul_mul_assoc, mul_smul_comm] <;> module

lemma Q_eq {n : ℕ} (i j : Fin n → Fin 3) (a b c : Fin n → ℍ[ℝ]) :
    OMA.S_mo_483663.quadraticValue i j a b c =
      fun x => ∑ t, termf (i t) (j t) (a t) (b t) (c t) x := by
  funext x
  rfl

lemma key {n : ℕ} (i j : Fin n → Fin 3) (a b c : Fin n → ℍ[ℝ]) :
    (2 : ℝ) • OMA.S_mo_483663.quadraticValue i j a b c ![0, 1, 0] =
      mid (OMA.S_mo_483663.quadraticValue i j a b c) 1 1 1
      + mid (OMA.S_mo_483663.quadraticValue i j a b c) qi 1 (-qi)
      + mid (OMA.S_mo_483663.quadraticValue i j a b c) 1 qk (-1)
      - mid (OMA.S_mo_483663.quadraticValue i j a b c) qi qk (-qi) := by
  rw [Q_eq]
  simp only [mid_sum, Finset.smul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => term_id (i t) (j t) (a t) (b t) (c t)

end OMAPf

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483663.main) := by
  intro h
  obtain ⟨n, i, j, a, b, c, hQ⟩ := h ℍ[ℝ]
  have hz : ∀ x0 x1 x2 : ℍ[ℝ], x1 ≠ 0 → x1 = x0 * x1⁻¹ * x2 →
      OMAPf.mid (OMA.S_mo_483663.quadraticValue i j a b c) x0 x1 x2 = 0 := by
    intro x0 x1 x2 h1 h2
    apply OMAPf.mid_zero
    intro s hs
    exact (hQ _ (OMAPf.pt_one_ne s x0 x1 x2 h1)).2 (OMAPf.memS x0 x1 x2 s hs h2)
  have k := OMAPf.key i j a b c
  rw [hz 1 1 1 one_ne_zero OMAPf.base1, hz OMAPf.qi 1 (-OMAPf.qi) one_ne_zero OMAPf.base2,
    hz 1 OMAPf.qk (-1) OMAPf.qk_ne OMAPf.base3,
    hz OMAPf.qi OMAPf.qk (-OMAPf.qi) OMAPf.qk_ne OMAPf.base4] at k
  have k2 : OMA.S_mo_483663.quadraticValue i j a b c ![0, 1, 0] = 0 := by
    simpa using k
  have h3 := (hQ ![0, 1, 0] (by simp)).1 k2
  simp at h3
