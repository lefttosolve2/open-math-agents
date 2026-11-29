import OMAStatements.S_arxiv_2506_20778
import Mathlib

/-! Proof of Theorem 2 of arXiv:2506.20778 by direct computation. With `z = -2 (1 + ι)` one has
`conj z + z = -4` and `conj z * z = 8`; the columns and (since `8 ≠ 0`, as `char K ≠ 2`) the rows of
`H` are orthogonal with squared norm `8`. Expanding `(x_p, x_q)` gives
`8 δ + conj z H H + z H H + δ conj z z H H`, which yields `12` on the diagonal and, in each of the
three cases for `p ≠ q`, a product equal to `16`. The frame operator is `8 (d + conj z + z + conj z z) I
= 96 I`, and every standard basis vector is `(8 (1 + z))⁻¹ ∑_j H_{lj} x_{lj}` with `1 + z ≠ 0`
because `-1/2` is not a square root of `-1` in `K`. -/

namespace OMA.P2506_20778

open OMA.S_arxiv_2506_20778

universe u

section
variable {L : Type*} [Field L] {d : ℕ}

lemma sum_expand (f : Fin d → L) (a b : Fin d) (u v : L) :
    ∑ k, f k * ((1 + if k = a then u else 0) * (1 + if k = b then v else 0)) =
      ∑ k, f k + u * f a + v * f b + (if a = b then u * v * f a else 0) := by
  have h : ∀ k, f k * ((1 + if k = a then u else 0) * (1 + if k = b then v else 0)) =
      f k + (if k = a then u * f k else 0) + (if k = b then v * f k else 0) +
        (if k = a then (if k = b then u * v * f k else 0) else 0) := by
    intro k; split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end

theorem main' :
    ∀ (K L : Type u) [Field K] [Field L] [Algebra K L],
    (∀ t : K, t ^ 2 + 1 ≠ 0) → ∀ ι : L, ι ^ 2 + 1 = 0 →
    IntermediateField.adjoin K ({ι} : Set L) = ⊤ →
    ∀ conj : L ≃ₐ[K] L, conj ι = -ι →
    ∀ d : ℕ, (d : K) = 8 →
    ∀ H : Matrix (Fin d) (Fin d) K, (∀ i j, H i j ^ 2 = 1) →
    H.transpose * H = (d : K) • 1 →
    IsSIC conj (12 : K) 16 96 (fun p : Fin d × Fin d => fun k =>
      algebraMap K L (H k p.2) * (1 + if k = p.1 then -2 * (1 + ι) else 0)) := by
  intro K L _ _ _ hK ι hι _ conj hconj d hd H hH hHH
  have h2 : (2 : K) ≠ 0 := by
    intro h; apply hK 1; linear_combination h
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  set z : L := -2 * (1 + ι) with hz
  have hcz : conj z = -2 * (1 - ι) := by
    rw [hz, map_mul, map_neg, map_add, map_one, hconj, map_ofNat]; ring
  have hzsum : conj z + z = -4 := by rw [hcz, hz]; ring
  have hzprod : conj z * z = 8 := by rw [hcz, hz]; linear_combination (-4 : L) * hι
  have hdL : (d : L) = 8 := by
    have := congrArg (algebraMap K L) hd; rw [map_natCast, map_ofNat] at this; exact this
  -- column orthogonality
  have hcol : ∀ j j', ∑ k, H k j * H k j' = if j = j' then 8 else 0 := by
    intro j j'
    have := congrFun (congrFun hHH j) j'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      hd] at this
    rw [this]; split_ifs <;> simp
  -- row orthogonality
  have hHHt : H * H.transpose = (8 : K) • 1 := by
    have h1 : ((8 : K)⁻¹ • H.transpose) * H = 1 := by
      rw [Matrix.smul_mul, hHH, hd, smul_smul, inv_mul_cancel₀ h8, one_smul]
    have h2' := mul_eq_one_comm.mp h1
    rw [Matrix.mul_smul] at h2'
    calc H * H.transpose = (8 : K) • ((8 : K)⁻¹ • (H * H.transpose)) := by
          rw [smul_smul, mul_inv_cancel₀ h8, one_smul]
      _ = (8 : K) • 1 := by rw [h2']
  have hrow : ∀ k l, ∑ j, H k j * H l j = if k = l then 8 else 0 := by
    intro k l
    have := congrFun (congrFun hHHt k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] at this
    rw [this]; split_ifs <;> simp
  set xx : Fin d × Fin d → Fin d → L := fun p k =>
    algebraMap K L (H k p.2) * (1 + if k = p.1 then z else 0) with hxx
  have hconjx : ∀ p k, conj (xx p k) =
      algebraMap K L (H k p.2) * (1 + if k = p.1 then conj z else 0) := by
    intro p k
    simp only [hxx, map_mul, AlgEquiv.commutes, map_add, map_one]
    split_ifs <;> simp
  have hform : ∀ p q : Fin d × Fin d, form conj (xx p) (xx q) =
      algebraMap K L (if p.2 = q.2 then 8 else 0) +
        conj z * algebraMap K L (H p.1 p.2 * H p.1 q.2) +
        z * algebraMap K L (H q.1 p.2 * H q.1 q.2) +
        (if p.1 = q.1 then conj z * z * algebraMap K L (H p.1 p.2 * H p.1 q.2) else 0) := by
    intro p q
    unfold form
    have e : ∀ k, conj (xx p k) * xx q k = algebraMap K L (H k p.2 * H k q.2) *
        ((1 + if k = p.1 then conj z else 0) * (1 + if k = q.1 then z else 0)) := by
      intro k; rw [hconjx]; simp only [hxx, map_mul]; ring
    simp only [e]
    rw [sum_expand, ← map_sum, hcol]
  have hsq : ∀ i j, algebraMap K L (H i j * H i j) = 1 := by
    intro i j; rw [← sq, hH, map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have : (2 : K) ^ 7 = 0 := by linear_combination h
    exact pow_ne_zero 7 h2 this
  · simp [sq]
  · intro p
    rw [hform]
    simp only [if_true, hsq, map_ofNat]
    linear_combination hzsum + hzprod
  · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
    rw [hform, hform]
    dsimp only
    have hsq2 : ∀ i j j', (algebraMap K L (H i j * H i j')) ^ 2 = 1 := by
      intro i j j'; rw [← map_pow, mul_pow, hH, hH, one_mul, map_one]
    rw [mul_comm (H q1 q2) (H q1 p2), mul_comm (H p1 q2) (H p1 p2)]
    by_cases h1 : p1 = q1
    · subst h1
      have h2 : p2 ≠ q2 := fun h => hpq (by rw [h])
      simp only [h2, Ne.symm h2, if_false, if_true, map_zero, zero_add, map_ofNat]
      have hs := hsq2 p1 p2 q2
      set s := algebraMap K L (H p1 p2 * H p1 q2)
      linear_combination (conj z + z + conj z * z + 4) * s ^ 2 * hzsum +
        (conj z + z + conj z * z + 4) * s ^ 2 * hzprod + 16 * hs
    · by_cases h2 : p2 = q2
      · subst h2
        simp only [h1, Ne.symm h1, if_false, if_true, add_zero, hsq, map_ofNat, mul_one]
        linear_combination (conj z + z + 12) * hzsum
      · simp only [h1, Ne.symm h1, h2, Ne.symm h2, if_false, add_zero, map_zero, zero_add,
          map_ofNat]
        have hs := hsq2 p1 p2 q2
        have ht := hsq2 q1 p2 q2
        set s := algebraMap K L (H p1 p2 * H p1 q2)
        set t := algebraMap K L (H q1 p2 * H q1 q2)
        linear_combination s * t * (conj z + z - 4) * hzsum +
          (-2 * s * t + s ^ 2 + t ^ 2) * hzprod + 8 * hs + 8 * ht
  · ext k l
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have e : ∀ i j, xx (i, j) k * conj (xx (i, j) l) = algebraMap K L (H k j * H l j) *
        ((1 + if k = i then z else 0) * (1 + if l = i then conj z else 0)) := by
      intro i j; rw [hconjx]; simp only [hxx, map_mul]; ring
    simp only [e, ← Finset.sum_mul, ← map_sum, hrow]
    by_cases hkl : k = l
    · subst hkl
      have hterm : ∀ i, (1 + if k = i then z else 0) * (1 + if k = i then conj z else 0) =
          1 + if k = i then z + conj z + z * conj z else 0 := by
        intro i; split_ifs <;> ring
      simp only [if_true, hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, map_ofNat, hdL]
      linear_combination (8 : L) * hzsum + (8 : L) * hzprod
    · simp [hkl]
  · have h1z : (1 + z) ≠ 0 := by
      intro h
      have h2L : (2 : L) ≠ 0 := by
        have := (map_ne_zero (algebraMap K L)).mpr h2; rwa [map_ofNat] at this
      have hk : (2 : K) * (-1 / 2) = -1 := by field_simp
      have hw : (2 : L) * algebraMap K L (-1 / 2) = -1 := by
        rw [← map_ofNat (algebraMap K L) 2, ← map_mul, hk, map_neg, map_one]
      have hι' : ι = algebraMap K L (-1 / 2) := by
        apply mul_left_cancel₀ h2L
        rw [hw]; rw [hz] at h; linear_combination -h
      apply hK (-1 / 2)
      apply (algebraMap K L).injective
      rw [map_add, map_pow, ← hι', map_one, map_zero]; exact hι
    have h8L : algebraMap K L 8 ≠ 0 := (map_ne_zero (algebraMap K L)).mpr h8
    have hc : algebraMap K L 8 * (1 + z) ≠ 0 := mul_ne_zero h8L h1z
    have hcomb : ∀ l, ∑ j, algebraMap K L (H l j) • xx (l, j) =
        (algebraMap K L 8 * (1 + z)) • Pi.single l (1 : L) := by
      intro l; funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hxx]
      have e : ∀ j, algebraMap K L (H l j) * (algebraMap K L (H k j) *
          (1 + if k = l then z else 0)) =
          algebraMap K L (H k j * H l j) * (1 + if k = l then z else 0) := by
        intro j; rw [map_mul]; ring
      simp only [e, ← Finset.sum_mul, ← map_sum, hrow]
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl]
    have hsingle : ∀ l (c : L), Pi.single l c ∈ Submodule.span L (Set.range xx) := by
      intro l c
      have : Pi.single l c = (c * (algebraMap K L 8 * (1 + z))⁻¹) •
          ∑ j, algebraMap K L (H l j) • xx (l, j) := by
        rw [hcomb, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
        funext k; simp [Pi.single_apply]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, j), rfl⟩))
    rw [eq_top_iff]
    intro v _
    rw [← Finset.univ_sum_single v]
    exact Submodule.sum_mem _ fun l _ => hsingle l (v l)

end OMA.P2506_20778

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20778.main := OMA.P2506_20778.main'
