import OMAStatements.S_mo_480138
import Mathlib


namespace OMA.S_mo_480138.Disproof

open MvPolynomial

abbrev R := MvPolynomial (Fin 2) ℂ

noncomputable def p0 : Fin 2 → ℂ := ![0, 0]
noncomputable def q0 : Fin 2 → ℂ := ![1, 0]

noncomputable def vv (f : R) : Fin 4 → ℂ :=
  ![eval p0 (pderiv 0 f), eval p0 (pderiv 1 f), eval q0 (pderiv 0 f), eval q0 (pderiv 1 f)]

noncomputable def Lam (c : Fin 4 → ℂ) (f : R) : ℂ := ∑ k, vv f k * c k

theorem Lam_eq (c : Fin 4 → ℂ) (f : R) : Lam c f =
    eval p0 (pderiv 0 f) * c 0 + eval p0 (pderiv 1 f) * c 1 +
      eval q0 (pderiv 0 f) * c 2 + eval q0 (pderiv 1 f) * c 3 := by
  simp [Lam, vv, Fin.sum_univ_four]

noncomputable def fs : Fin 4 → R := ![X 0 ^ 2 - X 0, X 0 ^ 3 - X 0 ^ 2, X 1, X 0 * X 1]

theorem closure_lemma (c : Fin 4 → ℂ) (G : Set R)
    (hG : ∀ g ∈ G, eval p0 g = eval q0 g ∧ Lam c g = 0) :
    ∀ f ∈ Algebra.adjoin ℂ G, eval p0 f = eval q0 f ∧ Lam c f = 0 := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap r =>
    refine ⟨by simp, ?_⟩
    rw [Lam_eq]
    simp [MvPolynomial.algebraMap_eq]
  | add x y _ _ hx hy =>
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    have h1 := hx.2
    have h2 := hy.2
    rw [Lam_eq] at h1 h2 ⊢
    simp only [map_add]
    linear_combination h1 + h2
  | mul x y _ _ hx hy =>
    obtain ⟨hxe, h1⟩ := hx
    obtain ⟨hye, h2⟩ := hy
    refine ⟨by simp [hxe, hye], ?_⟩
    rw [Lam_eq] at h1 h2 ⊢
    simp only [pderiv_mul, map_add, map_mul]
    linear_combination (eval p0 y) * h1 + (eval p0 x) * h2
      - (eval q0 ((pderiv 0) x) * c 2 + eval q0 ((pderiv 1) x) * c 3) * hye
      - (eval q0 ((pderiv 0) y) * c 2 + eval q0 ((pderiv 1) y) * c 3) * hxe

noncomputable def Af : Subalgebra ℂ R := Algebra.adjoin ℂ (Set.range fs)

theorem fs_mem (j : Fin 4) : fs j ∈ Af := Algebra.subset_adjoin ⟨j, rfl⟩

theorem u_mem : (X 0 ^ 2 - X 0 : R) ∈ Af := fs_mem 0

theorem C_mem (c : ℂ) : (C c : R) ∈ Af := Af.algebraMap_mem c

theorem pow_mem_aux (w : R) (h0 : w ∈ Af) (h1 : w * X 0 ∈ Af) :
    ∀ a : ℕ, w * X 0 ^ a ∈ Af ∧ w * X 0 ^ (a + 1) ∈ Af := by
  intro a
  induction a with
  | zero => simpa using ⟨h0, h1⟩
  | succ a ih =>
    refine ⟨ih.2, ?_⟩
    have e : w * X 0 ^ (a + 1 + 1) = (X 0 ^ 2 - X 0) * (w * X 0 ^ a) + w * X 0 ^ (a + 1) := by
      ring
    rw [e]
    exact add_mem (mul_mem u_mem ih.1) ih.2

theorem yx_mem (a : ℕ) : (X 1 * X 0 ^ a : R) ∈ Af := by
  refine (pow_mem_aux (X 1) (fs_mem 2) ?_ a).1
  have h : (X 0 * X 1 : R) ∈ Af := fs_mem 3
  rwa [mul_comm] at h

theorem ux_mem (a : ℕ) : ((X 0 ^ 2 - X 0) * X 0 ^ a : R) ∈ Af := by
  refine (pow_mem_aux _ u_mem ?_ a).1
  have h : (X 0 ^ 3 - X 0 ^ 2 : R) ∈ Af := fs_mem 1
  have e : ((X 0 ^ 2 - X 0) * X 0 : R) = X 0 ^ 3 - X 0 ^ 2 := by ring
  rwa [e]

theorem xpow_mem (a : ℕ) : (X 0 ^ (a + 1) - X 0 : R) ∈ Af := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : (X 0 ^ (a + 1 + 1) - X 0 : R) = (X 0 ^ 2 - X 0) * X 0 ^ a + (X 0 ^ (a + 1) - X 0) := by
      ring
    rw [e]
    exact add_mem (ux_mem a) ih

theorem decomp (h : R) : h - C (eval q0 h - eval p0 h) * X 0 ∈ Af := by
  induction h using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    rcases hb : s 1 with _ | b
    · rcases ha : s 0 with _ | a
      · simp [p0, q0]
        exact C_mem c
      · simpa [p0, q0, mul_sub] using mul_mem (C_mem c) (xpow_mem a)
    · simp [p0, q0]
      have e : (C c * (X 0 ^ s 0 * X 1 ^ (b + 1)) : R) = C c * ((X 1 * X 0 ^ s 0) * X 1 ^ b) := by
        ring
      rw [e]
      exact mul_mem (C_mem c) (mul_mem (yx_mem _) (pow_mem (fs_mem 2) b))
  | add p q hp hq =>
    convert add_mem hp hq using 1
    simp only [map_add, map_sub]
    ring

theorem fs_eval (k : Fin 4) : eval p0 (fs k) = eval q0 (fs k) := by
  fin_cases k <;> simp [fs, p0, q0]

theorem Lam_fs (c : Fin 4 → ℂ) : Lam c (fs 0) = -c 0 + c 2 ∧ Lam c (fs 1) = c 2 ∧
    Lam c (fs 2) = c 1 + c 3 ∧ Lam c (fs 3) = c 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Lam_eq, fs, p0, q0, pderiv_X] <;> ring

end OMA.S_mo_480138.Disproof

open OMA.S_mo_480138.Disproof MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480138.main) := by
  intro H
  have hprop : Algebra.adjoin ℂ (Set.range fs) ≠ ⊤ := by
    intro htop
    have hx : (X 0 : R) ∈ Algebra.adjoin ℂ (Set.range fs) := htop ▸ Algebra.mem_top
    have := (closure_lemma 0 (Set.range fs) (by
      rintro _ ⟨k, rfl⟩
      exact ⟨fs_eval k, by simp [Lam]⟩) _ hx).1
    simp [p0, q0] at this
  have hind : ∀ j : Fin (2 + 2), fs j ∉ Algebra.adjoin ℂ (fs '' {k | k ≠ j}) := by
    intro j hj
    have := (closure_lemma (![![1, 0, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 0], ![0, -1, 0, 1]] j) _
      (by
        rintro _ ⟨k, hk, rfl⟩
        refine ⟨fs_eval k, ?_⟩
        fin_cases j <;> fin_cases k <;> simp_all [Lam_fs]) _ hj).2
    fin_cases j <;> simp [Lam_fs] at this
  obtain ⟨g, hle, hne⟩ := H 2 le_rfl fs hind hprop

  have hge : ∀ i, eval p0 (g i) = eval q0 (g i) := by
    intro i
    by_contra hi
    apply hne
    set h := g i with hh
    set t := eval q0 h - eval p0 h with ht
    have ht0 : t ≠ 0 := fun h0 => hi (by rw [sub_eq_zero] at h0; exact h0.symm)
    have hX0 : (X 0 : R) ∈ Algebra.adjoin ℂ (Set.range g) := by
      have e : (X 0 : R) = C t⁻¹ * (h - (h - C t * X 0)) := by
        rw [sub_sub_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ht0, C_1, one_mul]
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _)
        (sub_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (hle (decomp h)))
    rw [eq_top_iff, ← MvPolynomial.adjoin_range_X]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact hX0
    · exact hle (fs_mem 2)

  let W : Matrix (Fin 4) (Fin 4) ℂ := fun i k => if h : i.val < 3 then vv (g ⟨i.val, h⟩) k else 0
  have hdet : W.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 3 (fun k => by simp [W])
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hLg : ∀ i, Lam v (g i) = 0 := by
    intro i
    have := congrFun hv ⟨i.val, by omega⟩
    simpa [W, Matrix.mulVec, dotProduct, Lam] using this
  have hcl := closure_lemma v (Set.range g) (by
    rintro _ ⟨i, rfl⟩
    exact ⟨hge i, hLg i⟩)
  have h0 := (hcl _ (hle (fs_mem 0))).2
  have h1 := (hcl _ (hle (fs_mem 1))).2
  have h2 := (hcl _ (hle (fs_mem 2))).2
  have h3 := (hcl _ (hle (fs_mem 3))).2
  simp only [Lam_fs] at h0 h1 h2 h3
  apply hv0
  funext k
  fin_cases k
  · simp; linear_combination -h0 + h1
  · simp; linear_combination h2 - h3
  · simpa using h1
  · simpa using h3
