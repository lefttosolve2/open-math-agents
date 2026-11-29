import OMAStatements.S_mo_153865

/-!
# Polynomial null vectors modulo an ideal (MO 153865)

Let `M` be an `n × n` matrix over a commutative ring `R`, `I ≠ ⊤` an ideal with `det M ∈ I`.
Call `P r` the statement that `det (M.submatrix f g) ∈ I` for all maps `f g : Fin r → Fin n`.
`P 0` fails (the empty determinant is `1`) while `P (n + 1)` holds (no injective `Fin (n+1) → Fin n`,
so two columns coincide). Let `s + 1` be the least `r` with `P r`, and pick `rows, cols` with
`Δ = det (M.submatrix rows cols) ∉ I`. Then `cols` is injective and misses some column `c₀`
(otherwise `rows, cols` are bijections and `Δ = ± det M ∈ I`). With `cols' = Fin.cons c₀ cols`, the
vector `v (cols' k) = (-1)^k det (M.submatrix rows (cols' ∘ k.succAbove))` (zero elsewhere) satisfies
`v c₀ = Δ ∉ I`, and by Laplace expansion along the first row
`(M v)_i = det (M.submatrix (Fin.cons i rows) cols') ∈ I`. The entries of `v` are integer polynomials
in the entries of `M`, giving an expression `w` with `good w`. Since the expressions are countable,
a surjective enumeration exists, and any surjective enumeration hits `w`; `Nat.find` yields the
least good index.
-/

namespace OMA.MO153865Proof

open Matrix MvPolynomial

variable {R : Type*} [CommRing R]

/-- All `r × r` (possibly degenerate) minors lie in `I`. -/
def AllMinors {n : ℕ} (I : Ideal R) (M : Matrix (Fin n) (Fin n) R) (r : ℕ) : Prop :=
  ∀ f g : Fin r → Fin n, det (M.submatrix f g) ∈ I

lemma det_mem_of_not_inj_col {n r : ℕ} (I : Ideal R) (M : Matrix (Fin n) (Fin n) R)
    (f g : Fin r → Fin n) (h : ¬ Function.Injective g) : det (M.submatrix f g) ∈ I := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, g a = g b ∧ a ≠ b := by
    by_contra hc
    push Not at hc
    exact h fun a b hab => hc a b hab
  rw [Matrix.det_zero_of_column_eq hne (fun k => by simp [hab])]
  exact I.zero_mem

lemma det_mem_of_not_inj_row {n r : ℕ} (I : Ideal R) (M : Matrix (Fin n) (Fin n) R)
    (f g : Fin r → Fin n) (h : ¬ Function.Injective f) : det (M.submatrix f g) ∈ I := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    by_contra hc
    push Not at hc
    exact h fun a b hab => hc a b hab
  rw [Matrix.det_zero_of_row_eq hne (by ext k; simp [hab])]
  exact I.zero_mem

lemma laplace {n s : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin n) (rows : Fin s → Fin n)
    (cols' : Fin (s + 1) → Fin n) :
    det (M.submatrix (Fin.cons i rows) cols') = ∑ k : Fin (s + 1),
      (-1) ^ (k : ℕ) * M i (cols' k) * det (M.submatrix rows (cols' ∘ k.succAbove)) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (Fin.cons i rows : Fin (s + 1) → Fin n) ∘ Fin.succ = rows :=
    funext fun j => Fin.cons_succ _ _ _
  simp only [submatrix_apply, Fin.cons_zero, submatrix_submatrix, hc]

lemma exists_good {n : ℕ} (I : Ideal R) (M : Matrix (Fin n) (Fin n) R) (hI : I ≠ ⊤)
    (hdet : M.det ∈ I) :
    ∃ w : Fin n → MvPolynomial (Fin n × Fin n) ℤ,
      (∃ i, eval₂Hom (Int.castRingHom R) (fun ij : Fin n × Fin n => M ij.1 ij.2) (w i) ∉ I) ∧
      ∀ i, (M *ᵥ (eval₂Hom (Int.castRingHom R) (fun ij : Fin n × Fin n => M ij.1 ij.2) ∘ w)) i
        ∈ I := by
  classical
  set ev := eval₂Hom (Int.castRingHom R) (fun ij : Fin n × Fin n => M ij.1 ij.2) with hev_def
  have hPn : AllMinors I M (n + 1) := fun f g => det_mem_of_not_inj_col I M f g fun hg => by
    have := Fintype.card_le_of_injective g hg
    simp at this
  have hPex : ∃ r, AllMinors I M r := ⟨n + 1, hPn⟩
  have hPr : AllMinors I M (Nat.find hPex) := Nat.find_spec hPex
  have hr0 : Nat.find hPex ≠ 0 := by
    intro h0
    rw [h0] at hPr
    have h1 := hPr Fin.elim0 Fin.elim0
    rw [Matrix.det_isEmpty] at h1
    exact hI ((Ideal.eq_top_iff_one I).mpr h1)
  obtain ⟨s, hs⟩ : ∃ s, Nat.find hPex = s + 1 := Nat.exists_eq_succ_of_ne_zero hr0
  have hns : ¬ AllMinors I M s := Nat.find_min hPex (by omega)
  have hle : Nat.find hPex ≤ n + 1 := Nat.find_min' hPex hPn
  rw [hs] at hPr
  obtain ⟨rows, cols, hΔ⟩ : ∃ rows cols : Fin s → Fin n, det (M.submatrix rows cols) ∉ I := by
    by_contra hc
    push Not at hc
    exact hns hc
  have hcolinj : Function.Injective cols := by
    by_contra h
    exact hΔ (det_mem_of_not_inj_col I M rows cols h)
  have hrowinj : Function.Injective rows := by
    by_contra h
    exact hΔ (det_mem_of_not_inj_row I M rows cols h)
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 ∉ Set.range cols := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective cols := fun c => hall c
    have h1 := Fintype.card_le_of_surjective cols hsurj
    have h2 := Fintype.card_le_of_injective cols hcolinj
    simp only [Fintype.card_fin] at h1 h2
    have hsn : s = n := le_antisymm h2 h1
    subst hsn
    have hrb : Function.Bijective rows := (Finite.injective_iff_bijective).mp hrowinj
    apply hΔ
    have heq : M.submatrix rows cols =
        (M.submatrix (Equiv.ofBijective rows hrb) id).submatrix id
          (Equiv.ofBijective cols ⟨hcolinj, hsurj⟩) := by
      ext a b
      rfl
    rw [heq, Matrix.det_permute', Matrix.det_permute]
    exact I.mul_mem_left _ (I.mul_mem_left _ hdet)
  set cols' : Fin (s + 1) → Fin n := Fin.cons c0 cols with hcols'
  have hcinj : Function.Injective cols' := Fin.cons_injective_iff.mpr ⟨hc0, hcolinj⟩
  let Xm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := fun i j => X (i, j)
  let w : Fin n → MvPolynomial (Fin n × Fin n) ℤ := fun c => ∑ k : Fin (s + 1),
    if cols' k = c then (-1) ^ (k : ℕ) * det (Xm.submatrix rows (cols' ∘ k.succAbove)) else 0
  have hevdet : ∀ g : Fin s → Fin n, ev (det (Xm.submatrix rows g)) = det (M.submatrix rows g) := by
    intro g
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [Xm, ev, RingHom.mapMatrix_apply]
    exact MvPolynomial.eval₂_X _ _ _
  have hevw : ∀ c, ev (w c) = ∑ k : Fin (s + 1),
      if cols' k = c then (-1) ^ (k : ℕ) * det (M.submatrix rows (cols' ∘ k.succAbove)) else 0 := by
    intro c
    simp only [w, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [map_mul, hevdet, map_pow, map_neg, map_one]
    · exact map_zero ev
  refine ⟨w, ⟨c0, ?_⟩, fun i => ?_⟩
  · rw [hevw, Finset.sum_eq_single (0 : Fin (s + 1))]
    · have h0 : cols' 0 = c0 := by rw [hcols']; rfl
      have hc : cols' ∘ (0 : Fin (s + 1)).succAbove = cols := by
        funext j
        simp [hcols', Fin.succAbove_zero]
      rw [if_pos h0, hc]
      simpa using hΔ
    · intro k _ hk
      rw [if_neg]
      intro h
      apply hk
      apply hcinj
      rw [h]
      rw [hcols']
      rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hsum : (M *ᵥ (ev ∘ w)) i = ∑ k : Fin (s + 1),
        (-1) ^ (k : ℕ) * M i (cols' k) * det (M.submatrix rows (cols' ∘ k.succAbove)) := by
      simp only [mulVec, dotProduct, Function.comp_apply, hevw, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      ring
    rw [hsum, ← laplace]
    exact hPr (Fin.cons i rows) cols'

lemma countable_expr (n : ℕ) : Countable (OMA.S_mo_153865.Expressions n) := by
  have : Countable (MvPolynomial (Fin n × Fin n) ℤ) := by
    refine Function.Injective.countable
      (f := fun p : MvPolynomial (Fin n × Fin n) ℤ => AddMonoidAlgebra.coeff p) ?_
    intro a b h
    cases a
    cases b
    cases h
    rfl
  unfold OMA.S_mo_153865.Expressions
  infer_instance

end OMA.MO153865Proof

theorem OMA.solution : type_of% @OMA.S_mo_153865.main := by
  intro K _ d n I M hI hdet ev good
  have := OMA.MO153865Proof.countable_expr n
  refine ⟨exists_surjective_nat _, fun enum henum => ?_⟩
  obtain ⟨w, hw⟩ := OMA.MO153865Proof.exists_good I M hI hdet
  obtain ⟨k0, hk0⟩ := henum w
  have hex : ∃ k, good (enum k) := ⟨k0, by rw [hk0]; exact hw⟩
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
