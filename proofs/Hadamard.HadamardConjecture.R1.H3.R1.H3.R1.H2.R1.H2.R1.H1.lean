import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
# Hall's four-row completion theorem

Hall proved that four missing sign rows can be filled at orders divisible by
four; see E. Verheiden, *Arithmetical Properties of Combinatorial Matrices*,
https://thesis.caltech.edu/2899/ . This proof selects four orthogonal residual
columns by counting in their parity class, recovers the full residual Gram
matrix from those columns, and uses a four-point Walsh transform to supply
the missing signs. The given rows are preserved individually.
-/

/-! Converting a rank-four Gram factor with the Hall column types to sign rows. -/

open scoped BigOperators

namespace HadamardResearch.HallCompletion

/-- The column types of Hall's rank-four Gram factor in a basis of orthogonal rays. -/
def HallColumn (p : ℝ) (v : Fin 4 → ℝ) : Prop :=
  (∃ j : Fin 4, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ i, v i = if i = j then 2 * s else 0) ∨
  ((∀ i, v i = 1 ∨ v i = -1) ∧ ∏ i, v i = p)

private def walsh (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  if j.val = 0 then -p
  else if j.val = 1 then if i.val = 1 ∨ i.val = 3 then -1 else 1
  else if j.val = 2 then if i.val = 2 ∨ i.val = 3 then -1 else 1
  else if i.val = 1 ∨ i.val = 2 then -1 else 1

private noncomputable def transform (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => walsh p i j / 2

private theorem walsh_sign (p : ℝ) (hp : p = 1 ∨ p = -1) (i j : Fin 4) :
    walsh p i j = 1 ∨ walsh p i j = -1 := by
  rcases hp with rfl | rfl <;> fin_cases i <;> fin_cases j <;> norm_num [walsh]

private theorem walsh_product (p : ℝ) (i : Fin 4) : ∏ j, walsh p i j = -p := by
  fin_cases i <;> simp [Fin.prod_univ_four, walsh]

private theorem transform_orthogonal (p : ℝ) (hp : p = 1 ∨ p = -1) :
    (transform p).transpose * transform p = 1 := by
  ext i j
  rcases hp with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, transform, walsh, Matrix.one_apply]

private theorem sign_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem half_sum_sign (u : Fin 4 → ℝ) (hu : ∀ i, u i = 1 ∨ u i = -1)
    (hp : ∏ i, u i = -1) :
    (∑ i, u i) / 2 = 1 ∨ (∑ i, u i) / 2 = -1 := by
  rw [Fin.prod_univ_four] at hp
  rw [Fin.sum_univ_four]
  rcases hu 0 with h0 | h0 <;> rcases hu 1 with h1 | h1 <;>
    rcases hu 2 with h2 | h2 <;> rcases hu 3 with h3 | h3 <;>
    norm_num [h0, h1, h2, h3] at hp <;> norm_num [h0, h1, h2, h3]

/-- A single orthogonal transform converts axes and fixed-parity dense columns to signs. -/
theorem exists_sign_gram_factor {ι : Type*} (V : Matrix (Fin 4) ι ℝ)
    (p : ℝ) (hp : p = 1 ∨ p = -1) (hV : ∀ j, HallColumn p fun i => V i j) :
    ∃ W : Matrix (Fin 4) ι ℝ, (∀ i j, W i j = 1 ∨ W i j = -1) ∧
      W.transpose * W = V.transpose * V := by
  classical
  refine ⟨transform p * V, ?_, ?_⟩
  · intro i j
    rcases hV j with ⟨k, s, hs, hk⟩ | ⟨hs, hprod⟩
    · have h : (transform p * V) i j = walsh p i k * s := by
        simp [Matrix.mul_apply, hk, mul_ite, transform]
        ring
      rw [h]
      exact sign_mul (walsh_sign p hp i k) hs
    · have h : ∏ a, walsh p i a * V a j = -1 := by
        rw [Finset.prod_mul_distrib, walsh_product, hprod]
        rcases hp with rfl | rfl <;> norm_num
      have hval : (transform p * V) i j = (∑ a, walsh p i a * V a j) / 2 := by
        rw [Matrix.mul_apply, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        simp only [transform]
        ring
      rw [hval]
      exact half_sum_sign _ (fun a => sign_mul (walsh_sign p hp i a) (hs a)) h
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (transform p).transpose,
      transform_orthogonal p hp, Matrix.one_mul]

/-- A rank-four Gram factor of Hall column type suffices to complete the original rows. -/
theorem exists_hadamard_completion_of_four_gram {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1)
    (V : Matrix (Fin 4) (Fin (n + 4)) ℝ)
    (hGram : A.transpose * A + V.transpose * V = ↑(n + 4 : ℕ))
    (p : ℝ) (hp : p = 1 ∨ p = -1) (hV : ∀ j, HallColumn p fun i => V i j) :
    ∃ H : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ,
      Hadamard.IsHadamard' H ∧ ∀ i j, H (Fin.castAdd 4 i) j = A i j := by
  classical
  obtain ⟨W, hW, hWV⟩ := exists_sign_gram_factor V p hp hV
  let e : Fin n ⊕ Fin 4 ≃ Fin (n + 4) := finSumFinEquiv
  let H : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ :=
    fun i j => Sum.elim (fun k => A k j) (fun k => W k j) (e.symm i)
  refine ⟨H, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    rw [Finset.mem_insert, Finset.mem_singleton]
    cases h : e.symm i with
    | inl a => simpa only [H, h, Sum.elim_inl] using hA a j
    | inr a => simpa only [H, h, Sum.elim_inr] using hW a j
  · have hAW : A.transpose * A + W.transpose * W = ↑(n + 4 : ℕ) := by rwa [hWV]
    ext i j
    calc
      (H.transpose * H) i j = (A.transpose * A + W.transpose * W) i j := by
        let f (a : Fin n ⊕ Fin 4) : ℝ :=
          Sum.elim (fun k => A k i * A k j) (fun k => W k i * W k j) a
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
        calc
          _ = ∑ a, f (e.symm a) := by
            apply Finset.sum_congr rfl
            intro a _
            cases h : e.symm a <;> simp [H, f, h]
          _ = _ := by rw [e.symm.sum_comp f, Fintype.sum_sum_type]; rfl
      _ = _ := congrArg (fun M : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ => M i j) hAW
  · intro i j
    change Sum.elim (fun k => A k j) (fun k => W k j) (e.symm (e (Sum.inl i))) = A i j
    rw [e.symm_apply_apply]
    rfl

end HadamardResearch.HallCompletion

/-! The dense columns of a rank-four Hall factor share one parity. -/

open scoped BigOperators

namespace HadamardResearch.HallCompletion

/-- Four sign coordinates have product a sign. -/
private theorem sign_product (v : Fin 4 → ℝ) (hv : ∀ i, v i = 1 ∨ v i = -1) :
    (∏ i, v i) = 1 ∨ (∏ i, v i) = -1 := by
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;>
    rcases hv 2 with h2 | h2 <;> rcases hv 3 with h3 | h3 <;>
    norm_num [Fin.prod_univ_four, h0, h1, h2, h3]

private theorem sign_sum_product (w : Fin 4 → ℝ)
    (hw : ∀ i, w i = 1 ∨ w i = -1)
    (hs : (∑ i, w i) = 0 ∨ (∑ i, w i) = 4 ∨ (∑ i, w i) = -4) :
    (∏ i, w i) = 1 := by
  rcases hw 0 with w0 | w0 <;> rcases hw 1 with w1 | w1 <;>
    rcases hw 2 with w2 | w2 <;> rcases hw 3 with w3 | w3 <;>
    norm_num [Fin.sum_univ_four, w0, w1, w2, w3] at hs <;>
    norm_num [Fin.prod_univ_four, w0, w1, w2, w3]

/-- Two sign vectors with dot product divisible by four have equal products. -/
private theorem dense_product_eq (u v : Fin 4 → ℝ)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ i, v i = 1 ∨ v i = -1)
    (hdot : (∑ i, u i * v i) = 0 ∨ (∑ i, u i * v i) = 4 ∨
      (∑ i, u i * v i) = -4) : (∏ i, u i) = ∏ i, v i := by
  have hp : (∏ i, u i) * (∏ i, v i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply sign_sum_product _ _ hdot
    intro i
    rcases hu i with h | h <;> rcases hv i with h' | h' <;> norm_num [h, h']
  rcases sign_product u hu with h | h <;> rcases sign_product v hv with h' | h' <;>
    norm_num [h, h'] at hp <;> norm_num [h, h']

/-- Sparse columns and pairwise compatible dense columns have a common Hall parity. -/
theorem exists_common_hall_parity {ι : Type*} (V : Matrix (Fin 4) ι ℝ)
    (hV : ∀ j, (∃ k : Fin 4, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ i, V i j = if i = k then 2 * s else 0) ∨
      (∀ i, V i j = 1 ∨ V i j = -1))
    (hdot : ∀ j k, (∀ i, V i j = 1 ∨ V i j = -1) →
      (∀ i, V i k = 1 ∨ V i k = -1) →
      (∑ i, V i j * V i k) = 0 ∨ (∑ i, V i j * V i k) = 4 ∨
        (∑ i, V i j * V i k) = -4) :
    ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ j, HallColumn p fun i => V i j := by
  classical
  by_cases h : ∃ j, ∀ i, V i j = 1 ∨ V i j = -1
  · obtain ⟨j, hj⟩ := h
    refine ⟨∏ i, V i j, sign_product _ hj, ?_⟩
    intro k
    rcases hV k with hs | hd
    · exact Or.inl hs
    · exact Or.inr ⟨hd, (dense_product_eq _ _ hd hj (hdot k j hd hj))⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro j
    rcases hV j with hs | hd
    · exact Or.inl hs
    · exact False.elim (h ⟨j, hd⟩)

end HadamardResearch.HallCompletion

/-! Recover the complete residual Gram matrix of a partial Hadamard matrix
from four selected residual rows. The trace identity rules out any remaining
orthogonal component. -/

open Matrix
open scoped Matrix BigOperators

namespace HadamardResearch.HallCompletion

variable {J : Type*} [Fintype J]

private theorem trace_rigidity (G : Matrix J J ℝ) (V : Matrix (Fin 4) J ℝ) (c : ℝ)
    (sym : Gᵀ = G) (square : G * G = c • G) (tr : G.trace = 4*c)
    (fixed : V * G = c • V) (norm : V * Vᵀ = c • 1) : Vᵀ * V = G := by
  let P := Vᵀ * V
  have symP : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have pg : P * G = c • P := by rw [show P = Vᵀ * V from rfl, Matrix.mul_assoc, fixed, Matrix.mul_smul]
  have gp : G * P = c • P := by
    have h := congrArg Matrix.transpose pg
    simpa only [Matrix.transpose_mul, sym, symP, Matrix.transpose_smul] using h
  have pp : P * P = c • P := by
    change (Vᵀ * V) * (Vᵀ * V) = c • (Vᵀ * V)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, norm, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have trP : P.trace = 4*c := by
    rw [show P = Vᵀ * V from rfl, Matrix.trace_mul_comm, norm, Matrix.trace_smul, Matrix.trace_one]
    simp [mul_comm]
  have sq : (G-P) * (G-P) = c • (G-P) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, square, gp, pg, pp, sub_self, sub_zero, smul_sub]
  have hz : (G-P) = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, sym, symP, sq,
      Matrix.trace_smul, Matrix.trace_sub, tr, trP, sub_self, smul_zero]
  exact (sub_eq_zero.mp hz).symm

/-- Half of the four selected rows, in their original order. -/
noncomputable def selectedHalf (G : Matrix J J ℝ) (s : Fin 4 → J) : Matrix (Fin 4) J ℝ :=
  fun i j => G (s i) j / 2

/-- A symmetric scaled projection with trace 4c is determined by a 4I
principal submatrix: the selected half-rows realize its entire Gram matrix. -/
theorem selectedHalf_gram (G : Matrix J J ℝ) (s : Fin 4 → J) (c : ℝ)
    (sym : Gᵀ = G) (square : G * G = c • G) (tr : G.trace = 4*c)
    (basis : ∀ i j, G (s i) (s j) = if i=j then 4 else 0) :
    (selectedHalf G s)ᵀ * selectedHalf G s = G := by
  apply trace_rigidity G _ c sym square tr
  · ext i j
    have h := congrFun (congrFun square (s i)) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    change (∑ x, (G (s i) x / 2) * G x j) = c * (G (s i) j / 2)
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, h]
    ring
  · ext i j
    have h := congrFun (congrFun square (s i)) (s j)
    have sy x y : G x y = G y x := congrFun (congrFun sym y) x
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h ⊢
    change (∑ x, (G (s i) x / 2) * (G (s j) x / 2)) = _
    calc
      _ = (∑ x, G (s i) x * G x (s j)) / 4 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        rw [sy (s j) x]
        ring
      _ = _ := by rw [h, basis]; split_ifs <;> ring

end HadamardResearch.HallCompletion

/-! Completion from the two parity classes of a residual Gram matrix. -/

open Matrix
open scoped Matrix BigOperators

namespace HadamardResearch.HallCompletion

private theorem sparse_column (v : Fin 4 → ℝ)
    (values : ∀ i, v i = 0 ∨ v i = 2 ∨ v i = -2) (norm : ∑ i, v i * v i = 4) :
    ∃ k : Fin 4, ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      ∀ i, v i = if i = k then 2*sign else 0 := by
  obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    simp [h] at norm
  have val : v k = 2 ∨ v k = -2 := (values k).resolve_left hk
  have sq : v k * v k = 4 := by rcases val with h | h <;> rw [h] <;> norm_num
  have erased : ∑ i ∈ Finset.univ.erase k, v i * v i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), sq] at norm
    linarith
  have other (i : Fin 4) (hne : i ≠ k) : v i = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp erased
      i (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩)
    exact mul_self_eq_zero.mp h
  refine ⟨k, v k / 2, ?_, ?_⟩
  · rcases val with h | h <;> rw [h] <;> norm_num
  · intro i
    by_cases h : i = k
    · subst i
      rw [if_pos rfl]
      ring
    · simp [h, other i h]

/-- For a scaled projection with Hall's two entry classes, selecting a
single-class 4I principal submatrix recovers a binary factor of the whole Gram. -/
theorem sign_factor_of_parity_basis {J : Type*} [Fintype J]
    (G : Matrix J J ℝ) (s : Fin 4 → J) (c : ℝ) (color : J → Bool)
    (sym : Gᵀ = G) (square : G*G = c • G) (tr : G.trace = 4*c)
    (diag : ∀ j, G j j = 4)
    (basis : ∀ i j, G (s i) (s j) = if i=j then 4 else 0)
    (one_color : ∀ i, color (s i) = color (s 0))
    (same : ∀ j k, color j = color k → G j k = 0 ∨ G j k = 4 ∨ G j k = -4)
    (cross : ∀ j k, color j ≠ color k → G j k = 2 ∨ G j k = -2) :
    ∃ p : ℝ, (p = 1 ∨ p = -1) ∧
      ∀ j, HallColumn p fun i => selectedHalf G s i j := by
  let V := selectedHalf G s
  have hG : Vᵀ*V = G := selectedHalf_gram G s c sym square tr basis
  have dot (j k : J) : (∑ i, V i j * V i k) = G j k :=
    congrFun (congrFun hG j) k
  have dense_color (j : J) (dense : ∀ i, V i j = 1 ∨ V i j = -1) :
      color j ≠ color (s 0) := by
    intro h
    have e := same (s 0) j h.symm
    have d := dense 0
    change G (s 0) j / 2 = 1 ∨ G (s 0) j / 2 = -1 at d
    rcases e with e | e | e <;> norm_num [e] at d
  apply exists_common_hall_parity V
  · intro j
    by_cases h : color j = color (s 0)
    · left
      apply sparse_column
      · intro i
        have e := same (s i) j ((one_color i).trans h.symm)
        change G (s i) j / 2 = 0 ∨ G (s i) j / 2 = 2 ∨ G (s i) j / 2 = -2
        rcases e with e | e | e <;> norm_num [e]
      · exact (dot j j).trans (diag j)
    · right
      intro i
      have e := cross (s i) j (by rw [one_color i]; exact Ne.symm h)
      change G (s i) j / 2 = 1 ∨ G (s i) j / 2 = -1
      rcases e with e | e <;> norm_num [e]
  · intro j k hj hk
    rw [dot]
    apply same
    have h := dense_color j hj
    have h' := dense_color k hk
    cases ej : color j <;> cases ek : color k <;> cases e : color (s 0) <;> simp_all

end HadamardResearch.HallCompletion

/-! Selecting four orthogonal columns of the residual Gram matrix in Hall completion. -/

open scoped BigOperators

namespace HadamardResearch.HallCompletion

/-- A populated parity class contains four mutually orthogonal Gram columns. -/
theorem select_four_of_parity_row_norm {ι κ : Type*} [Fintype ι]
    (G : Matrix ι ι ℝ) (parity : ι → κ) (a : ι)
    (hsymm : ∀ i j, G i j = G j i) (hdiag : ∀ i, G i i = 4)
    (henergy : ∀ i, ∑ j, G i j ^ 2 = 4 * (Fintype.card ι : ℝ))
    (hwithin : ∀ i j, parity i = parity j → G i j = 0 ∨ G i j = 4 ∨ G i j = -4)
    (hcross : ∀ i j, parity i ≠ parity j → G i j = 2 ∨ G i j = -2) :
    ∃ e : Fin 4 ↪ ι, (∀ i, parity (e i) = parity a) ∧
      ∀ i j, i ≠ j → G (e i) (e j) = 0 := by
  classical
  let C : Finset ι := Finset.univ.filter fun j => parity j = parity a
  let neighbors (i : ι) := C.filter fun j => G i j ≠ 0
  have hmem (j : ι) : j ∈ C ↔ parity j = parity a := by simp [C]
  have hsize (i : ι) (hi : i ∈ C) : 4 * (neighbors i).card = C.card := by
    have hsame : (∑ j ∈ C, G i j ^ 2) = 16 * ((neighbors i).card : ℝ) := by
      calc
        _ = ∑ j ∈ C, if G i j ≠ 0 then (16 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          rcases hwithin i j ((hmem i).mp hi |>.trans ((hmem j).mp hj).symm) with h | h | h <;>
            norm_num [h]
        _ = _ := by rw [← Finset.sum_filter]; simp [neighbors, nsmul_eq_mul, mul_comm]
    have hother : (∑ j ∈ Cᶜ, G i j ^ 2) = 4 * (Cᶜ.card : ℝ) := by
      calc
        _ = ∑ _j ∈ Cᶜ, (4 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : j ∉ C := Finset.mem_compl.mp hj
          rcases hcross i j (fun eq => hj' ((hmem j).mpr (eq.symm.trans ((hmem i).mp hi)))) with h | h <;>
            norm_num [h]
        _ = _ := by simp [nsmul_eq_mul, mul_comm]
    have hsum := Finset.sum_add_sum_compl C (fun j => G i j ^ 2)
    rw [hsame, hother, henergy] at hsum
    have hcard : (C.card : ℝ) + (Cᶜ.card : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast Finset.card_add_card_compl C
    have : (4 : ℝ) * ((neighbors i).card : ℝ) = C.card := by linarith
    exact_mod_cast this
  have hpositive : 0 < C.card := Finset.card_pos.mpr ⟨a, (hmem a).mpr rfl⟩
  have select (m : ℕ) (hm : m ≤ 4) :
      ∃ s : Finset ι, s ⊆ C ∧ s.card = m ∧ (s : Set ι).Pairwise (fun i j => G i j = 0) := by
    induction m with
    | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    | succ m ih =>
      obtain ⟨s, hsub, hcard, horth⟩ := ih (by omega)
      let covered := s.biUnion neighbors
      have hsum : (∑ i ∈ s, (neighbors i).card) = s.card * (C.card / 4) := by
        calc
          _ = ∑ _i ∈ s, C.card / 4 := by
            apply Finset.sum_congr rfl
            intro i hi
            have hh := hsize i (hsub hi)
            omega
          _ = _ := by simp
      have hless : covered.card < C.card := by
        have hle := (show covered.card ≤ ∑ i ∈ s, (neighbors i).card from Finset.card_biUnion_le)
        rw [hsum, hcard] at hle
        have hle' : m * (C.card / 4) ≤ 3 * (C.card / 4) := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨b, hb, hbout⟩ := Finset.exists_mem_notMem_of_card_lt_card hless
      have hbnot : b ∉ s := by
        intro hbs
        exact hbout (Finset.mem_biUnion.mpr ⟨b, hbs, by simp [neighbors, hb, hdiag]⟩)
      refine ⟨insert b s, Finset.insert_subset hb hsub, by simp [Finset.card_insert_of_notMem hbnot, hcard], ?_⟩
      rw [Finset.coe_insert]
      apply Set.Pairwise.insert_of_notMem hbnot horth
      intro i hi
      have hzero : G i b = 0 := by
        by_contra hne
        exact hbout (Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mpr ⟨hb, hne⟩)⟩)
      exact ⟨(hsymm b i).trans hzero, hzero⟩
  obtain ⟨s, hsub, hcard, horth⟩ := select 4 le_rfl
  let f : Fin 4 ≃ s := (s.equivFinOfCardEq hcard).symm
  let e : Fin 4 ↪ ι := ⟨fun i => (f i : ι), fun _ _ h => f.injective (Subtype.ext h)⟩
  refine ⟨e, fun i => (hmem _).mp (hsub (f i).property), ?_⟩
  intro i j hij
  exact horth (f i).property (f j).property (fun h => hij (e.injective h))

/-- The Gram matrix to be supplied by the missing four rows. -/
noncomputable def partialResidual {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ) :
    Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ :=
  ((n + 4 : ℕ) : ℝ) • 1 - A.transpose * A

/-- The product of the entries of a sign column. -/
noncomputable def columnParity {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (j : Fin (n + 4)) : ℝ := ∏ i, A i j

theorem partialResidual_transpose {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ) :
    (partialResidual A).transpose = partialResidual A := by
  simp [partialResidual, Matrix.transpose_mul]

theorem partialResidual_square {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hA : A * A.transpose = ↑(n + 4 : ℕ)) :
    partialResidual A * partialResidual A = ((n + 4 : ℕ) : ℝ) • partialResidual A := by
  let c : ℝ := (n + 4 : ℕ)
  let B := A.transpose * A
  have hAA : A * A.transpose = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hA]
    ext i j
    by_cases h : i = j <;> simp [c, Matrix.natCast_apply, h]
  have hB : B * B = c • B := by
    calc
      _ = A.transpose * (A * A.transpose) * A := by simp only [B, Matrix.mul_assoc]
      _ = _ := by rw [hAA, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  change (c • 1 - B) * (c • 1 - B) = c • (c • 1 - B)
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hB, smul_sub]
  simp

theorem partialResidual_diag {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hsign : ∀ i j, A i j = 1 ∨ A i j = -1) (i : Fin (n + 4)) :
    partialResidual A i i = 4 := by
  have hdot : ∑ x, A x i * A x i = (n : ℝ) := by
    calc
      _ = ∑ _x : Fin n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases hsign j i with h | h <;> norm_num [h]
      _ = _ := by simp
  simp [partialResidual, Matrix.mul_apply, hdot]

theorem partialResidual_trace {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hsign : ∀ i j, A i j = 1 ∨ A i j = -1) :
    (partialResidual A).trace = 4 * ((n + 4 : ℕ) : ℝ) := by
  simp [Matrix.trace, partialResidual_diag A hsign, nsmul_eq_mul, mul_comm]

theorem add_partialResidual {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ) :
    A.transpose * A + partialResidual A = ↑(n + 4 : ℕ) := by
  unfold partialResidual
  rw [add_comm (A.transpose * A), sub_add_cancel]
  ext i j
  by_cases h : i = j <;> simp [Matrix.natCast_apply, h]

theorem partialResidual_column_dot {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hA : A * A.transpose = ↑(n + 4 : ℕ)) (i j : Fin (n + 4)) :
    ∑ x, partialResidual A x i * partialResidual A x j =
      ((n + 4 : ℕ) : ℝ) * partialResidual A i j := by
  have h := congrArg (fun M : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ => M i j)
    (partialResidual_square A hA)
  have hsymm (x : Fin (n + 4)) : partialResidual A i x = partialResidual A x i := by
    exact (congrArg (fun M : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ => M i x)
      (partialResidual_transpose A)).symm
  simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hsymm] using h

/-- Elementary Cauchy bound from the positive square of the residual projection. -/
theorem partialResidual_entry_bounds {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hsign : ∀ i j, A i j = 1 ∨ A i j = -1) (hA : A * A.transpose = ↑(n + 4 : ℕ))
    (i j : Fin (n + 4)) : -(4 : ℝ) ≤ partialResidual A i j ∧ partialResidual A i j ≤ 4 := by
  let G := partialResidual A
  let c : ℝ := (n + 4 : ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hdot (i j : Fin (n + 4)) : (∑ x, G x i * G x j) = c * G i j :=
    partialResidual_column_dot A hA i j
  have hdiag (i : Fin (n + 4)) : G i i = 4 := partialResidual_diag A hsign i
  have hsq (s : ℝ) (hs : s ^ 2 = 1) : 0 ≤ 8 + 2 * s * G i j := by
    have hterm (x : Fin (n + 4)) : (G x i + s * G x j) ^ 2 =
        G x i * G x i + (2 * s) * (G x i * G x j) + G x j * G x j := by
      calc
        _ = G x i * G x i + (2 * s) * (G x i * G x j) + s ^ 2 * (G x j * G x j) := by ring
        _ = _ := by rw [hs, one_mul]
    apply nonneg_of_mul_nonneg_right (a := c) _ hc
    calc
      0 ≤ ∑ x, (G x i + s * G x j) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
      _ = _ := by
        simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hdot, hdiag]
        ring
  change -(4 : ℝ) ≤ G i j ∧ G i j ≤ 4
  constructor
  · have h := hsq 1 (by norm_num)
    linarith
  · have h := hsq (-1) (by norm_num)
    linarith

theorem columnParity_sign {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hsign : ∀ i j, A i j = 1 ∨ A i j = -1) (j : Fin (n + 4)) :
    columnParity A j = 1 ∨ columnParity A j = -1 := by
  apply sq_eq_one_iff.mp
  unfold columnParity
  rw [pow_two, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ _x : Fin n, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      rcases hsign i j with h | h <;> norm_num [h]
    _ = _ := by simp

private theorem classify_partialResidual {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hsign : ∀ i j, A i j = 1 ∨ A i j = -1) (hA : A * A.transpose = ↑(n + 4 : ℕ))
    (h4 : 4 ∣ n) (i j : Fin (n + 4)) (hij : i ≠ j) :
    (columnParity A i = columnParity A j →
      partialResidual A i j = 0 ∨ partialResidual A i j = 4 ∨ partialResidual A i j = -4) ∧
    (columnParity A i ≠ columnParity A j →
      partialResidual A i j = 2 ∨ partialResidual A i j = -2) := by
  classical
  let D : Finset (Fin n) := Finset.univ.filter fun x => A x i ≠ A x j
  have he (x : Fin n) : A x i * A x j = if x ∈ D then -1 else 1 := by
    rcases hsign x i with hi | hi <;> rcases hsign x j with hj | hj <;> norm_num [D, hi, hj]
  have hsum := Finset.sum_add_sum_compl D (fun x => A x i * A x j)
  have hprod := Finset.prod_mul_prod_compl D (fun x => A x i * A x j)
  have hdef : (∑ x ∈ D, A x i * A x j) = -(D.card : ℝ) := by
    calc
      _ = ∑ _x ∈ D, (-1 : ℝ) := Finset.sum_congr rfl (by intro x hx; simp [he, hx])
      _ = _ := by simp [nsmul_eq_mul]
  have hcomp : (∑ x ∈ Dᶜ, A x i * A x j) = (Dᶜ.card : ℝ) := by
    calc
      _ = ∑ _x ∈ Dᶜ, (1 : ℝ) := Finset.sum_congr rfl
        (by intro x hx; simp [he, Finset.mem_compl.mp hx])
      _ = _ := by simp
  have hcard : (D.card : ℝ) + (Dᶜ.card : ℝ) = (n : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl D).trans (Fintype.card_fin n)
  have hdot : ∑ x, A x i * A x j = (n : ℝ) - 2 * D.card := by
    rw [hdef, hcomp] at hsum
    linarith
  have hpdef : (∏ x ∈ D, A x i * A x j) = (-1 : ℝ) ^ D.card := by
    calc
      _ = ∏ _x ∈ D, (-1 : ℝ) := Finset.prod_congr rfl (by intro x hx; simp [he, hx])
      _ = _ := Finset.prod_const _
  have hpcomp : (∏ x ∈ Dᶜ, A x i * A x j) = 1 := by
    calc
      _ = ∏ _x ∈ Dᶜ, (1 : ℝ) := Finset.prod_congr rfl
        (by intro x hx; simp [he, Finset.mem_compl.mp hx])
      _ = _ := by simp
  have hparity : columnParity A i = columnParity A j ↔ Even D.card := by
    have hprod' : columnParity A i * columnParity A j = (-1 : ℝ) ^ D.card := by
      rw [columnParity, columnParity, ← Finset.prod_mul_distrib, ← hprod, hpdef, hpcomp, mul_one]
    have hsigns : columnParity A i = columnParity A j ↔ columnParity A i * columnParity A j = 1 := by
      rcases columnParity_sign A hsign i with hi | hi <;>
        rcases columnParity_sign A hsign j with hj | hj <;> norm_num [hi, hj]
    rw [hsigns, hprod', neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)]
  let z : ℤ := 2 * (D.card : ℤ) - (n : ℤ)
  have hz : partialResidual A i j = (z : ℝ) := by
    simp [partialResidual, Matrix.mul_apply, hij, hdot, z]
  have hb := partialResidual_entry_bounds A hsign hA i j
  rw [hz] at hb
  have hlow : (-4 : ℤ) ≤ z := by exact_mod_cast hb.1
  have hhigh : z ≤ 4 := by exact_mod_cast hb.2
  obtain ⟨k, hk⟩ := h4
  have hnat : (n : ℤ) = 4 * (k : ℤ) := by exact_mod_cast hk
  constructor
  · intro heq
    obtain ⟨m, hm⟩ := hparity.mp heq
    have hm' : (D.card : ℤ) = (m : ℤ) + (m : ℤ) := by exact_mod_cast hm
    have h : z = 0 ∨ z = 4 ∨ z = -4 := by
      dsimp only [z] at hlow hhigh ⊢
      omega
    rw [hz]
    rcases h with h | h | h <;> simp [h]
  · intro hne
    have hodd := Nat.not_even_iff_odd.mp (fun h => hne (hparity.mpr h))
    obtain ⟨m, hm⟩ := hodd
    have hm' : (D.card : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    have h : z = 2 ∨ z = -2 := by
      dsimp only [z] at hlow hhigh ⊢
      omega
    rw [hz]
    rcases h with h | h <;> simp [h]

theorem partialResidual_same_parity {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hsign : ∀ i j, A i j = 1 ∨ A i j = -1) (hA : A * A.transpose = ↑(n + 4 : ℕ))
    (h4 : 4 ∣ n) (i j : Fin (n + 4)) (hp : columnParity A i = columnParity A j) :
    partialResidual A i j = 0 ∨ partialResidual A i j = 4 ∨ partialResidual A i j = -4 := by
  by_cases h : i = j
  · subst j
    exact Or.inr (Or.inl (partialResidual_diag A hsign i))
  · exact (classify_partialResidual A hsign hA h4 i j h).1 hp

theorem partialResidual_cross_parity {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hsign : ∀ i j, A i j = 1 ∨ A i j = -1) (hA : A * A.transpose = ↑(n + 4 : ℕ))
    (h4 : 4 ∣ n) (i j : Fin (n + 4)) (hp : columnParity A i ≠ columnParity A j) :
    partialResidual A i j = 2 ∨ partialResidual A i j = -2 :=
  (classify_partialResidual A hsign hA h4 i j (fun h => hp (congrArg _ h))).2 hp

/-- A partial sign Hadamard matrix with four rows missing has four columns of the
same sign-product parity whose residual Gram entries are pairwise zero. -/
theorem select_four_partial_hadamard_columns {n : ℕ} (A : Matrix (Fin n) (Fin (n + 4)) ℝ)
    (hsign : ∀ i j, A i j = 1 ∨ A i j = -1) (hA : A * A.transpose = ↑(n + 4 : ℕ))
    (h4 : 4 ∣ n) (a : Fin (n + 4)) :
    ∃ e : Fin 4 ↪ Fin (n + 4), (∀ i, columnParity A (e i) = columnParity A a) ∧
      ∀ i j, i ≠ j → partialResidual A (e i) (e j) = 0 := by
  have hs (i j : Fin (n + 4)) : partialResidual A i j = partialResidual A j i :=
    (congrArg (fun M : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ => M i j)
      (partialResidual_transpose A)).symm
  refine select_four_of_parity_row_norm (partialResidual A) (columnParity A) a hs
    (partialResidual_diag A hsign) ?_ (partialResidual_same_parity A hsign hA h4)
    (partialResidual_cross_parity A hsign hA h4)
  intro i
  calc
    _ = ∑ j, partialResidual A j i * partialResidual A j i := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hs i j, pow_two]
    _ = _ := by
      rw [partialResidual_column_dot A hA, partialResidual_diag A hsign, Fintype.card_fin, mul_comm]

end HadamardResearch.HallCompletion

/-! Hall's four-row completion theorem for real sign matrices. -/

open Matrix
open scoped Matrix BigOperators

namespace HadamardResearch.HallCompletion

/-- Four missing rows can always be filled at an order divisible by four.
The completion keeps each supplied row at its original position. -/
theorem four_row_completion {n : ℕ} (h4 : 4 ∣ n) (A : Matrix (Fin n) (Fin (n+4)) ℝ)
    (sign : ∀ i j, A i j = 1 ∨ A i j = -1) (orth : A*Aᵀ = ↑(n+4 : ℕ)) :
    ∃ H : Matrix (Fin (n+4)) (Fin (n+4)) ℝ,
      Hadamard.IsHadamard' H ∧ ∀ i j, H (Fin.castAdd 4 i) j = A i j := by
  classical
  let G := partialResidual A
  let c : ℝ := (n+4 : ℕ)
  let color (j : Fin (n+4)) := decide (columnParity A j = 1)
  have same_iff (i j) : color i = color j ↔ columnParity A i = columnParity A j := by
    rcases columnParity_sign A sign i with h | h <;> rcases columnParity_sign A sign j with h' | h' <;>
      norm_num [color, h, h']
  have tr : G.trace = 4*c := partialResidual_trace A sign
  obtain ⟨s, hs, zero⟩ := select_four_partial_hadamard_columns A sign orth h4 0
  have basis (i j) : G (s i) (s j) = if i=j then 4 else 0 := by
    by_cases h : i = j
    · subst j; exact (partialResidual_diag A sign _).trans (if_pos rfl).symm
    · exact (zero i j h).trans (if_neg h).symm
  have g := selectedHalf_gram G s c (partialResidual_transpose A) (partialResidual_square A orth) tr basis
  obtain ⟨p, hp, cols⟩ := sign_factor_of_parity_basis G s c color (partialResidual_transpose A)
    (partialResidual_square A orth) tr (partialResidual_diag A sign) basis
    (fun i => (same_iff _ _).2 ((hs i).trans (hs 0).symm))
    (fun i j h => partialResidual_same_parity A sign orth h4 i j ((same_iff _ _).1 h))
    (fun i j h => partialResidual_cross_parity A sign orth h4 i j (fun e => h ((same_iff _ _).2 e)))
  apply exists_hadamard_completion_of_four_gram A sign (selectedHalf G s) _ p hp cols
  rw [g]
  exact add_partialResidual A

end HadamardResearch.HallCompletion

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n h A signs orth
  exact HadamardResearch.HallCompletion.four_row_completion h A signs orth
