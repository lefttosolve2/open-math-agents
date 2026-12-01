import OMAStatements.S_mo_364759
import Mathlib

open Matrix

namespace OMA.W210b
open OMA.S_mo_364759

lemma realify_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (a b : Fin 2) :
    realify A (i, a) (j, b) = if a = b then (A i j).re
      else if a = 0 then -(A i j).im else (A i j).im := rfl

lemma realify_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    realify (A * B) = realify A * realify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [realify_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.re_sum, Complex.im_sum]
  fin_cases a <;> fin_cases b <;> simp [Complex.mul_re, Complex.mul_im, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib] <;>
    refine Finset.sum_congr rfl fun l _ => by ring

lemma realify_one {n : ℕ} : realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [realify_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = j <;> fin_cases a <;> fin_cases b <;> simp [h]

lemma realify_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    realify (star A) = (realify A)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [realify_apply, Matrix.star_apply, Matrix.transpose_apply]
  fin_cases a <;> fin_cases b <;> simp

lemma realify_diag {n : ℕ} (d : Fin n → ℂ) (i j : Fin n) (a b : Fin 2) :
    realify (Matrix.diagonal d) (i, a) (j, b) = if i = j then
      (if a = b then (d i).re else if a = 0 then -(d i).im else (d i).im) else 0 := by
  simp only [realify_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h]


lemma realify_star' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    star (realify A) = realify (star A) := by
  rw [realify_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma diag_SU_iff {n : ℕ} (d : Fin n → ℂ) :
    Matrix.diagonal d ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ↔
      (∀ i, d i * star (d i) = 1) ∧ ∏ i, d i = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.det_diagonal,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
  rfl

lemma diag_U_iff {n : ℕ} (d : Fin n → ℂ) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ ↔ (∀ i, d i * star (d i) = 1) := by
  rw [Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
  rfl

abbrev OG (n : ℕ) := Matrix.orthogonalGroup (Fin n × Fin 2) ℝ

lemma mem_norm {n : ℕ} {g : OG n} (h1 : ∀ h ∈ torus n, g * h * g⁻¹ ∈ torus n)
    (h2 : ∀ h ∈ torus n, g⁻¹ * h * g ∈ torus n) : g ∈ Subgroup.normalizer (torus n) := by
  intro h
  refine ⟨h1 h, fun hh => ?_⟩
  have := h2 _ hh
  simpa [mul_assoc] using this

lemma conj_mem {n : ℕ} (g : OG n) (P : Matrix (Fin n) (Fin n) ℂ)
    (hg : (g : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) = realify P)
    (hP : ∀ d, Matrix.diagonal d ∈ Matrix.specialUnitaryGroup (Fin n) ℂ →
      ∃ d', Matrix.diagonal d' ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ∧
        P * Matrix.diagonal d * star P = Matrix.diagonal d') :
    ∀ h ∈ torus n, g * h * g⁻¹ ∈ torus n := by
  rintro h ⟨d, hd, hh⟩
  obtain ⟨d', hd', he⟩ := hP d hd
  refine ⟨d', hd', ?_⟩
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val]
  change g.1 * h.1 * star g.1 = _
  rw [hg, hh, realify_star', ← realify_mul, ← realify_mul, he]

lemma conj_mem' {n : ℕ} (g : OG n) (P : Matrix (Fin n) (Fin n) ℂ)
    (hg : (g : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) = realify P)
    (hP : ∀ d, Matrix.diagonal d ∈ Matrix.specialUnitaryGroup (Fin n) ℂ →
      ∃ d', Matrix.diagonal d' ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ∧
        star P * Matrix.diagonal d * P = Matrix.diagonal d') :
    ∀ h ∈ torus n, g⁻¹ * h * g ∈ torus n := by
  rintro h ⟨d, hd, hh⟩
  obtain ⟨d', hd', he⟩ := hP d hd
  refine ⟨d', hd', ?_⟩
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val]
  change star g.1 * h.1 * g.1 = _
  rw [hg, hh, realify_star', ← realify_mul, ← realify_mul, he]

lemma fullTorus_norm {n : ℕ} (g : OG n) (hg : g ∈ fullTorus n) :
    g ∈ Subgroup.normalizer (torus n) := by
  obtain ⟨d, hd, hgd⟩ := hg
  rw [diag_U_iff] at hd
  refine mem_norm (conj_mem g _ hgd fun e he => ⟨e, he, ?_⟩)
    (conj_mem' g _ hgd fun e he => ⟨e, he, ?_⟩)
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    have := hd i
    simp only [Pi.star_apply] at this ⊢
    linear_combination e i * this
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    have := hd i
    simp only [Pi.star_apply] at this ⊢
    linear_combination e i * this

lemma perm_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n → ℂ) :
    σ.permMatrix ℂ * Matrix.diagonal e * star (σ.permMatrix ℂ) = Matrix.diagonal (e ∘ σ) := by
  ext i j
  simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.diagonal_apply,
    Equiv.toPEquiv_apply, PEquiv.toMatrix_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma perm_norm {n : ℕ} (g : OG n) (hg : g ∈ permutations n) :
    g ∈ Subgroup.normalizer (torus n) := by
  obtain ⟨σ, hgs⟩ := hg
  have key : ∀ τ : Equiv.Perm (Fin n), ∀ e, Matrix.diagonal e ∈
      Matrix.specialUnitaryGroup (Fin n) ℂ → Matrix.diagonal (e ∘ τ) ∈
      Matrix.specialUnitaryGroup (Fin n) ℂ := by
    intro τ e he
    rw [diag_SU_iff] at he ⊢
    exact ⟨fun i => he.1 (τ i), by rw [← he.2]; exact Equiv.prod_comp τ e⟩
  refine mem_norm (conj_mem g _ hgs fun e he => ⟨e ∘ σ, key σ e he, perm_conj σ e⟩)
    (conj_mem' g _ hgs fun e he => ⟨e ∘ ⇑(σ⁻¹), key σ⁻¹ e he, ?_⟩)
  have := perm_conj σ⁻¹ e
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix] at this ⊢
  simpa using this

lemma conjugation_conj {n : ℕ} (e : Fin n → ℂ) :
    (Matrix.diagonal fun p : Fin n × Fin 2 => if p.2 = 0 then (1:ℝ) else -1) *
      realify (Matrix.diagonal e) *
      (Matrix.diagonal fun p : Fin n × Fin 2 => if p.2 = 0 then (1:ℝ) else -1) =
      realify (Matrix.diagonal (star e)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, realify_diag, realify_diag]
  by_cases h : i = j <;> fin_cases a <;> fin_cases b <;> simp [h]

lemma conjugation_norm {n : ℕ} (g : OG n) (hg : g ∈ conjugation n) :
    g ∈ Subgroup.normalizer (torus n) := by
  have hst : star (g : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) = g := by
    rw [hg, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
  have main1 : ∀ h ∈ torus n, ∃ x : OG n, x ∈ torus n ∧
      x.1 = g.1 * h * g := by
    rintro h ⟨d, hd, hh⟩
    refine ⟨g * h * g⁻¹, ⟨star d, ?_, ?_⟩, ?_⟩
    · rw [diag_SU_iff] at hd ⊢
      refine ⟨fun i => by simpa [mul_comm] using hd.1 i, ?_⟩
      have := congrArg star hd.2
      simpa [star_prod] using this
    · rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val]
      change g.1 * h.1 * star g.1 = _
      rw [hst, hh, hg, conjugation_conj]
    · rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val]
      change g.1 * h.1 * star g.1 = _
      rw [hst]
  have ginv : g⁻¹ = g := by
    apply Subtype.ext
    rw [Matrix.UnitaryGroup.inv_val]; exact hst
  refine mem_norm (fun h hh => ?_) (fun h hh => ?_)
  · obtain ⟨x, hx, hxe⟩ := main1 h hh
    convert hx using 1
    apply Subtype.ext
    rw [hxe, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, ginv]
  · obtain ⟨x, hx, hxe⟩ := main1 h hh
    convert hx using 1
    apply Subtype.ext
    rw [hxe, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, ginv]

lemma closure_le_norm {n : ℕ} :
    Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) ≤
      Subgroup.normalizer (torus n) := by
  rw [Subgroup.closure_le]
  rintro g ((hg | hg) | hg)
  · exact fullTorus_norm g hg
  · exact conjugation_norm g hg
  · exact perm_norm g hg


lemma realify_mem {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    realify P ∈ Matrix.orthogonalGroup (Fin n × Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff] at hP ⊢
  rw [realify_star', ← realify_mul, hP, realify_one]

lemma realify_diag_real {n : ℕ} (d : Fin n → ℂ) (hd : ∀ l, (d l).im = 0) :
    realify (Matrix.diagonal d) = Matrix.diagonal fun p => (d p.1).re := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [realify_diag, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; fin_cases a <;> fin_cases b <;> simp [hd]
  · simp [h]

lemma sign_lemma {n : ℕ} (g : OG n) (hg : g ∈ Subgroup.normalizer (torus n)) (i j : Fin n)
    (hij : i ≠ j) : ∃ f : Fin n → ℝ, ∀ p q,
      g.1 p q * (if q.1 = i ∨ q.1 = j then -1 else 1) = f p.1 * g.1 p q := by
  set e : Fin n → ℂ := fun l => if l = i ∨ l = j then -1 else 1 with he
  have hSU : Matrix.diagonal e ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
    rw [diag_SU_iff]
    refine ⟨fun l => by by_cases h : l = i ∨ l = j <;> simp [he, h], ?_⟩
    have : e = fun l => (if l = i then (-1:ℂ) else 1) * (if l = j then (-1:ℂ) else 1) := by
      funext l
      by_cases h1 : l = i
      · subst h1; simp [he, hij]
      · by_cases h2 : l = j
        · subst h2; simp [he, h1, Ne.symm hij]
        · simp [he, h1, h2]
    rw [this, Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  let t : OG n := ⟨realify (Matrix.diagonal e), realify_mem hSU.1⟩
  have ht : t ∈ torus n := ⟨e, hSU, rfl⟩
  obtain ⟨d', hd', hX⟩ := (hg t).1 ht
  have hR : realify (Matrix.diagonal e) =
      Matrix.diagonal fun p => (if p.1 = i ∨ p.1 = j then (-1:ℝ) else 1) := by
    rw [realify_diag_real]
    · congr 1; funext p
      by_cases h : p.1 = i ∨ p.1 = j <;> simp [he, h]
    · intro l; by_cases h : l = i ∨ l = j <;> simp [he, h]
  have hX' : g.1 * realify (Matrix.diagonal e) * star g.1 = realify (Matrix.diagonal d') := by
    rw [← hX]; rfl
  have hsymm : (realify (Matrix.diagonal d'))ᵀ = realify (Matrix.diagonal d') := by
    rw [← hX', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hR,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have him : ∀ l, (d' l).im = 0 := by
    intro l
    have := congrFun (congrFun hsymm (l, 1)) (l, 0)
    rw [Matrix.transpose_apply, realify_diag, realify_diag] at this
    simp at this
    linarith
  rw [realify_diag_real d' him] at hX'
  have hGG : star g.1 * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 g.2
  have key : g.1 * realify (Matrix.diagonal e) =
      (Matrix.diagonal fun p => (d' p.1).re) * g.1 := by
    rw [← hX', Matrix.mul_assoc, hGG, Matrix.mul_one]
  rw [hR] at key
  refine ⟨fun l => (d' l).re, fun p q => ?_⟩
  have := congrFun (congrFun key p) q
  rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at this


lemma third {n : ℕ} (hn : 3 ≤ n) (c c' : Fin n) : ∃ m, m ≠ c ∧ m ≠ c' := by
  by_contra H
  push Not at H
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {c, c'} := fun m _ => by
    by_cases h : m = c
    · simp [h]
    · simp [H m h]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at this
  have := this.trans (Finset.card_insert_le _ _)
  simp at this
  omega

lemma row_unique {n : ℕ} (hn : 3 ≤ n) (g : OG n) (hg : g ∈ Subgroup.normalizer (torus n))
    (r c c' : Fin n) (a b a' b' : Fin 2) (h1 : g.1 (r, a) (c, b) ≠ 0)
    (h2 : g.1 (r, a') (c', b') ≠ 0) : c = c' := by
  by_contra hne
  obtain ⟨m, hm1, hm2⟩ := third hn c c'
  obtain ⟨f, hf⟩ := sign_lemma g hg c m (Ne.symm hm1)
  have e1 := hf (r, a) (c, b)
  have e2 := hf (r, a') (c', b')
  simp only [true_or, if_true] at e1
  have hc'1 : ¬ (c' = c ∨ c' = m) := by
    rintro (h | h)
    · exact hne h.symm
    · exact hm2 h.symm
  simp only [hc'1, if_false] at e2
  have k1 : (f r + 1) * g.1 (r, a) (c, b) = 0 := by linarith
  have k2 : (f r - 1) * g.1 (r, a') (c', b') = 0 := by linarith
  rcases mul_eq_zero.1 k1 with k | k
  · rcases mul_eq_zero.1 k2 with k' | k'
    · linarith
    · exact h2 k'
  · exact h1 k

lemma col_unique {n : ℕ} (hn : 3 ≤ n) (g : OG n) (hg : g ∈ Subgroup.normalizer (torus n))
    (r r' c : Fin n) (a b a' b' : Fin 2) (h1 : g.1 (r, a) (c, b) ≠ 0)
    (h2 : g.1 (r', a') (c, b') ≠ 0) : r = r' := by
  have hg' : g⁻¹ ∈ Subgroup.normalizer (torus n) := inv_mem hg
  have he : ∀ p q, (g⁻¹).1 p q = g.1 q p := by
    intro p q
    rw [Matrix.UnitaryGroup.inv_val]
    simp [Matrix.star_apply]
  exact row_unique hn g⁻¹ hg' c r r' b a b' a' (by rwa [he]) (by rwa [he])

lemma col_nonzero {n : ℕ} (g : OG n) (c : Fin n) : ∃ p, g.1 p (c, 0) ≠ 0 := by
  by_contra H
  push Not at H
  have hGG : star g.1 * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 g.2
  have := congrFun (congrFun hGG (c, 0)) (c, 0)
  simp [Matrix.mul_apply, H] at this

lemma realify_perm_mul {n : ℕ} (ρ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (i : Fin n) (a : Fin 2) (q : Fin n × Fin 2) :
    (realify (ρ.permMatrix ℂ) * M) (i, a) q = M (ρ i, a) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (ρ i)]
  · fin_cases a <;> simp [realify_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Fin.sum_univ_two]
  · intro r _ hr
    fin_cases a <;> simp [realify_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Fin.sum_univ_two, Ne.symm hr]
  · simp

lemma permMatrix_unitary {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    ρ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]


lemma block_conj {n : ℕ} (G M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hb : ∀ i a c b, i ≠ c → G (i, a) (c, b) = 0) (hM : ∀ i a c b, i ≠ c → M (i, a) (c, b) = 0)
    (l : Fin n) (a a' : Fin 2) :
    (G * M * star G) (l, a) (l, a') = ∑ b, ∑ b', G (l, a) (l, b) * M (l, b) (l, b') *
      G (l, a') (l, b') := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp [Matrix.star_apply]
    · intro c _ hc
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hM c b l b' hc, mul_zero]
    · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [Matrix.star_apply, hb l a' c b' (Ne.symm hc)]
  · simp

lemma block_rowdot {n : ℕ} (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hb : ∀ i a c b, i ≠ c → G (i, a) (c, b) = 0) (l : Fin n) (a a' : Fin 2) :
    (G * star G) (l, a) (l, a') = ∑ b, G (l, a) (l, b) * G (l, a') (l, b) := by
  have := block_conj G 1 hb (fun i a c b h => by simp [h]) l a a'
  rw [Matrix.mul_one] at this
  rw [this]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [Ne.symm hb']
  · simp

lemma rot_mem {n : ℕ} (g : OG n) (hb : ∀ i a c b, i ≠ c → g.1 (i, a) (c, b) = 0)
    (h1 : ∀ i, g.1 (i, 1) (i, 1) = g.1 (i, 0) (i, 0))
    (h2 : ∀ i, g.1 (i, 0) (i, 1) = - g.1 (i, 1) (i, 0))
    (h3 : ∀ i, g.1 (i, 0) (i, 0) ^ 2 + g.1 (i, 1) (i, 0) ^ 2 = 1) : g ∈ fullTorus n := by
  refine ⟨fun i => ⟨g.1 (i, 0) (i, 0), g.1 (i, 1) (i, 0)⟩, ?_, ?_⟩
  · rw [diag_U_iff]
    intro i
    apply Complex.ext
    · simp [Complex.mul_re]; nlinarith [h3 i]
    · simp [Complex.mul_im]; ring
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [realify_diag]
    by_cases h : i = j
    · subst h
      fin_cases a <;> fin_cases b <;> simp [h1, h2]
    · simp [h, hb i a j b h]


lemma det_lemma {n : ℕ} (g : OG n) (hg : g ∈ Subgroup.normalizer (torus n))
    (hb : ∀ i a c b, i ≠ c → g.1 (i, a) (c, b) = 0) (i j : Fin n) (hij : i ≠ j) :
    (g.1 (i, 0) (i, 0) * g.1 (i, 1) (i, 1) - g.1 (i, 0) (i, 1) * g.1 (i, 1) (i, 0)) *
    (g.1 (j, 0) (j, 0) * g.1 (j, 1) (j, 1) - g.1 (j, 0) (j, 1) * g.1 (j, 1) (j, 0)) = 1 := by
  set e : Fin n → ℂ := fun l => (if l = i then Complex.I else 1) *
    (if l = j then -Complex.I else 1) with he
  have hSU : Matrix.diagonal e ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
    rw [diag_SU_iff]
    refine ⟨fun l => ?_, ?_⟩
    · by_cases h1 : l = i
      · subst h1; simp [he, hij, Complex.ext_iff]
      · by_cases h2 : l = j
        · subst h2; simp [he, h1, Complex.ext_iff]
        · simp [he, h1, h2]
    · rw [he, Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq']
  let u : OG n := ⟨realify (Matrix.diagonal e), realify_mem hSU.1⟩
  have hu : u ∈ torus n := ⟨e, hSU, rfl⟩
  obtain ⟨e', he', hX⟩ := (hg u).1 hu
  have hX' : g.1 * realify (Matrix.diagonal e) * star g.1 = realify (Matrix.diagonal e') := by
    rw [← hX]; rfl
  have hM : ∀ i a c b, i ≠ c → realify (Matrix.diagonal e) (i, a) (c, b) = 0 := by
    intro i a c b h; rw [realify_diag]; simp [h]
  have hGG : g.1 * star g.1 = 1 := Matrix.mem_unitaryGroup_iff.1 g.2
  have ent : ∀ l a a', (realify (Matrix.diagonal e')) (l, a) (l, a') =
      ∑ b, ∑ b', g.1 (l, a) (l, b) * realify (Matrix.diagonal e) (l, b) (l, b') *
        g.1 (l, a') (l, b') := by
    intro l a a'
    rw [← hX', block_conj _ _ hb hM]
  have ei : e i = Complex.I := by simp [he, hij]
  have ej : e j = -Complex.I := by simp [he, Ne.symm hij]
  have Ei1 := ent i 1 0
  have Ei0 := ent i 0 0
  have Ej1 := ent j 1 0
  have Ej0 := ent j 0 0
  simp [realify_diag, Fin.sum_univ_two, ei, ej] at Ei1 Ei0 Ej1 Ej0
  have hothers : ∀ l, l ≠ i → l ≠ j → e' l = 1 := by
    intro l h1 h2
    have el : e l = 1 := by simp [he, h1, h2]
    have El1 := ent l 1 0
    have El0 := ent l 0 0
    simp [realify_diag, Fin.sum_univ_two, el] at El1 El0
    have r0 := block_rowdot g.1 hb l 0 0
    have r1 := block_rowdot g.1 hb l 1 0
    rw [hGG] at r0 r1
    simp [Fin.sum_univ_two] at r0 r1
    apply Complex.ext
    · simp; nlinarith
    · simp; nlinarith
  have hprod := ((diag_SU_iff e').1 he').2
  have hform : e' = fun l => (if l = i then e' i else 1) * (if l = j then e' j else 1) := by
    funext l
    by_cases h1 : l = i
    · subst h1; simp [hij]
    · by_cases h2 : l = j
      · subst h2; simp [h1]
      · simp [h1, h2, hothers l h1 h2]
  rw [hform, Finset.prod_mul_distrib] at hprod
  simp [Finset.prod_ite_eq'] at hprod
  have := congrArg Complex.re hprod
  simp [Complex.mul_re] at this
  rw [Ei1, Ei0, Ej1, Ej0] at this
  linear_combination this


lemma blockdiag_mem {n : ℕ} (hn : 3 ≤ n) (g : OG n) (hg : g ∈ Subgroup.normalizer (torus n))
    (hb : ∀ i a c b, i ≠ c → g.1 (i, a) (c, b) = 0) :
    g ∈ Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) := by
  have hGG : g.1 * star g.1 = 1 := Matrix.mem_unitaryGroup_iff.1 g.2
  have orth : ∀ l, g.1 (l, 0) (l, 0) ^ 2 + g.1 (l, 0) (l, 1) ^ 2 = 1 ∧
      g.1 (l, 1) (l, 0) ^ 2 + g.1 (l, 1) (l, 1) ^ 2 = 1 ∧
      g.1 (l, 0) (l, 0) * g.1 (l, 1) (l, 0) + g.1 (l, 0) (l, 1) * g.1 (l, 1) (l, 1) = 0 := by
    intro l
    have r0 := block_rowdot g.1 hb l 0 0
    have r1 := block_rowdot g.1 hb l 1 1
    have r2 := block_rowdot g.1 hb l 0 1
    rw [hGG] at r0 r1 r2
    simp [Fin.sum_univ_two] at r0 r1 r2
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  set δ : Fin n → ℝ := fun l => g.1 (l, 0) (l, 0) * g.1 (l, 1) (l, 1) -
    g.1 (l, 0) (l, 1) * g.1 (l, 1) (l, 0) with hδ
  have hdet : ∀ i j, i ≠ j → δ i * δ j = 1 := fun i j h => det_lemma g hg hb i j h
  let i0 : Fin n := ⟨0, by omega⟩
  have hall : ∀ l, δ l = δ i0 := by
    intro l
    by_cases hl : l = i0
    · rw [hl]
    obtain ⟨m, hm1, hm2⟩ := third hn l i0
    have a1 := hdet l m (Ne.symm hm1)
    have a2 := hdet i0 m (Ne.symm hm2)
    have hm0 : δ m ≠ 0 := by intro h; rw [h] at a1; simp at a1
    exact mul_right_cancel₀ hm0 (a1.trans a2.symm)
  have hsq : δ i0 * δ i0 = 1 := by
    obtain ⟨m, hm1, -⟩ := third hn i0 i0
    have := hdet i0 m (Ne.symm hm1)
    rwa [hall m] at this
  have hcases : δ i0 = 1 ∨ δ i0 = -1 := by
    have : (δ i0 - 1) * (δ i0 + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hcases with h1 | h1
  · apply Subgroup.subset_closure
    left; left
    have hd : ∀ l, δ l = 1 := fun l => (hall l).trans h1
    have k1 : ∀ l, (g.1 (l, 0) (l, 0) - g.1 (l, 1) (l, 1)) ^ 2 +
        (g.1 (l, 0) (l, 1) + g.1 (l, 1) (l, 0)) ^ 2 = 0 := by
      intro l
      have := hd l
      simp only [hδ] at this
      obtain ⟨o1, o2, o3⟩ := orth l
      nlinarith
    refine rot_mem g hb (fun l => ?_) (fun l => ?_) (fun l => ?_)
    · have := k1 l
      have : (g.1 (l, 0) (l, 0) - g.1 (l, 1) (l, 1)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (g.1 (l, 0) (l, 0) - g.1 (l, 1) (l, 1)),
          sq_nonneg (g.1 (l, 0) (l, 1) + g.1 (l, 1) (l, 0))]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    · have := k1 l
      have : (g.1 (l, 0) (l, 1) + g.1 (l, 1) (l, 0)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (g.1 (l, 0) (l, 0) - g.1 (l, 1) (l, 1)),
          sq_nonneg (g.1 (l, 0) (l, 1) + g.1 (l, 1) (l, 0))]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    · have := k1 l
      have : (g.1 (l, 0) (l, 1) + g.1 (l, 1) (l, 0)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (g.1 (l, 0) (l, 0) - g.1 (l, 1) (l, 1)),
          sq_nonneg (g.1 (l, 0) (l, 1) + g.1 (l, 1) (l, 0))]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      obtain ⟨o1, o2, o3⟩ := orth l
      have hb' : g.1 (l, 0) (l, 1) = - g.1 (l, 1) (l, 0) := by linarith
      rw [hb'] at o1
      linarith
  · have hd : ∀ l, δ l = -1 := fun l => (hall l).trans h1
    set sg : Fin n × Fin 2 → ℝ := fun p => if p.2 = 0 then 1 else -1 with hsg
    have hss : ∀ p, sg p * sg p = 1 := by
      intro p; by_cases h : p.2 = 0 <;> simp [hsg, h]
    have cjmem : Matrix.diagonal sg ∈ Matrix.orthogonalGroup (Fin n × Fin 2) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext p; exact hss p
    let cj : OG n := ⟨Matrix.diagonal sg, cjmem⟩
    have hcj : cj ∈ conjugation n := rfl
    have cjcj : cj * cj = 1 := by
      apply Subtype.ext
      change Matrix.diagonal sg * Matrix.diagonal sg = 1
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext p; exact hss p
    have e2 : ∀ i a q, (cj * g).1 (i, a) q = (if a = 0 then 1 else -1) * g.1 (i, a) q := by
      intro i a q
      change (Matrix.diagonal sg * g.1) (i, a) q = _
      rw [Matrix.diagonal_mul]
    have k1 : ∀ l, (g.1 (l, 0) (l, 0) + g.1 (l, 1) (l, 1)) ^ 2 +
        (g.1 (l, 0) (l, 1) - g.1 (l, 1) (l, 0)) ^ 2 = 0 := by
      intro l
      have := hd l
      simp only [hδ] at this
      obtain ⟨o1, o2, o3⟩ := orth l
      nlinarith
    have q1 : ∀ l, g.1 (l, 0) (l, 0) + g.1 (l, 1) (l, 1) = 0 := by
      intro l
      have := k1 l
      have : (g.1 (l, 0) (l, 0) + g.1 (l, 1) (l, 1)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (g.1 (l, 0) (l, 0) + g.1 (l, 1) (l, 1)),
          sq_nonneg (g.1 (l, 0) (l, 1) - g.1 (l, 1) (l, 0))]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have q2 : ∀ l, g.1 (l, 0) (l, 1) - g.1 (l, 1) (l, 0) = 0 := by
      intro l
      have := k1 l
      have : (g.1 (l, 0) (l, 1) - g.1 (l, 1) (l, 0)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (g.1 (l, 0) (l, 0) + g.1 (l, 1) (l, 1)),
          sq_nonneg (g.1 (l, 0) (l, 1) - g.1 (l, 1) (l, 0))]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hrot : cj * g ∈ fullTorus n := by
      refine rot_mem (cj * g) (fun i a c b h => ?_) (fun l => ?_) (fun l => ?_) (fun l => ?_)
      · rw [e2, hb i a c b h, mul_zero]
      · rw [e2, e2]; simp; linarith [q1 l]
      · rw [e2, e2]; simp; linarith [q2 l]
      · rw [e2, e2]; simp
        obtain ⟨o1, o2, o3⟩ := orth l
        have := q2 l
        have hb' : g.1 (l, 0) (l, 1) = g.1 (l, 1) (l, 0) := by linarith
        rw [hb'] at o1
        linarith
    have : g = cj * (cj * g) := by rw [← mul_assoc, cjcj, one_mul]
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl (Or.inr hcj)))
      (Subgroup.subset_closure (Or.inl (Or.inl hrot)))

end OMA.W210b

open OMA.W210b OMA.S_mo_364759 in
theorem OMA.solution : type_of% @OMA.S_mo_364759.main := by
  intro k hk
  have hn : 3 ≤ k + 1 := by omega
  refine le_antisymm ?_ closure_le_norm
  intro g hg
  have hc := fun c => col_nonzero g c
  choose P hP using hc
  let τ : Fin (k + 1) → Fin (k + 1) := fun c => (P c).1
  have hτ : ∀ r a c b, g.1 (r, a) (c, b) ≠ 0 → r = τ c := by
    intro r a c b h
    exact col_unique hn g hg r (P c).1 c a b (P c).2 0 h (hP c)
  have hinj : Function.Injective τ := by
    intro c c' hcc
    have h1 : g.1 ((P c).1, (P c).2) (c, 0) ≠ 0 := hP c
    have h2 : g.1 ((P c').1, (P c').2) (c', 0) ≠ 0 := hP c'
    have h3 : (P c').1 = (P c).1 := hcc.symm
    rw [h3] at h2
    exact row_unique hn g hg (P c).1 c c' (P c).2 0 (P c').2 0 h1 h2
  let T : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  let π : OG (k + 1) := ⟨realify ((T⁻¹).permMatrix ℂ), realify_mem (permMatrix_unitary _)⟩
  have hπ : π ∈ permutations (k + 1) := ⟨T⁻¹, rfl⟩
  have hπN : π ∈ Subgroup.normalizer (torus (k + 1)) := perm_norm π hπ
  have e' : ∀ i a q, (π⁻¹ * g).1 (i, a) q = g.1 (τ i, a) q := by
    intro i a q
    change (star (realify ((T⁻¹).permMatrix ℂ)) * g.1) (i, a) q = _
    rw [realify_star', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, inv_inv,
      realify_perm_mul]
    rfl
  have hb : ∀ i a c b, i ≠ c → (π⁻¹ * g).1 (i, a) (c, b) = 0 := by
    intro i a c b h
    rw [e']
    by_contra hne
    exact h (hinj (hτ _ _ _ _ hne))
  have hgN : π⁻¹ * g ∈ Subgroup.normalizer (torus (k + 1)) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hπN) hg
  have : g = π * (π⁻¹ * g) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr hπ))
    (blockdiag_mem hn _ hgN hb)
