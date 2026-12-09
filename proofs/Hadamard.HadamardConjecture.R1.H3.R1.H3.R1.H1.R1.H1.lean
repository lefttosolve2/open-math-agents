import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H1_R1

-- Step Hadamard.HadamardConjecture.R1.H3.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R1.H1.R1
-- Credit: @AscentSB
-- H1 := ∀ q : ℕ, IsPrimePow q →     (∃ A, Hadamard.IsHadamard' (n := q + 1) A) →     ∃ M, Hadamard.IsHadamard' (n := q * (q + 1)) M

-- Đoković's generalization of Scarpis's theorem (arXiv:1601.00635): from a Hadamard matrix A of
-- order q + 1 (q a prime power, F = GF(q)), normalize A, take its core c, and build the
-- q(q+1) matrix with blocks A'⊗j, jᵀ⊗c_r and rows c(i r + k). The hypothesis q ≡ 3 (mod 4) is not used.

open Matrix Finset

namespace ScarpisDok

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Đoković's block matrix on `(Option F × F)`, built from a normalized matrix `a`. -/
def blk (a : Option F → Option F → ℝ) (p z : Option F × F) : ℝ :=
  match p.1, z.1 with
  | none, u => a (some p.2) u
  | some r, none => a (some r) (some z.2)
  | some r, some i => a (some (i * r + p.2)) (some z.2)

lemma pm_mul {u v : ℝ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) : u * v = 1 ∨ u * v = -1 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num

lemma sq_one {u : ℝ} (hu : u = 1 ∨ u = -1) : u * u = 1 := by
  rcases hu with rfl | rfl <;> norm_num

section
variable (a : Option F → Option F → ℝ)

lemma rowsum (hrow : ∀ y, a none y = 1) (hcol : ∀ x, a x none = 1)
    (horth : ∀ x x', x ≠ x' → ∑ y, a x y * a x' y = 0) (x : F) :
    ∑ t, a (some x) (some t) = -1 := by
  have h := horth none (some x) (by simp)
  rw [Fintype.sum_option] at h
  simp only [hrow, hcol, one_mul] at h
  linarith

lemma dot (hpm : ∀ x y, a x y = 1 ∨ a x y = -1) (hcol : ∀ x, a x none = 1)
    (horth : ∀ x x', x ≠ x' → ∑ y, a x y * a x' y = 0) (x y : F) :
    ∑ t, a (some x) (some t) * a (some y) (some t) =
      if x = y then (Fintype.card F : ℝ) else -1 := by
  split_ifs with hxy
  · subst hxy
    simp [sq_one (hpm _ _)]
  · have h := horth (some x) (some y) (by simpa using hxy)
    rw [Fintype.sum_option] at h
    simp only [hcol, one_mul] at h
    linarith

lemma orth (hpm : ∀ x y, a x y = 1 ∨ a x y = -1) (hrow : ∀ y, a none y = 1)
    (hcol : ∀ x, a x none = 1) (horth : ∀ x x', x ≠ x' → ∑ y, a x y * a x' y = 0)
    (p p' : Option F × F) :
    ∑ z, blk a p z * blk a p' z =
      if p = p' then ((Fintype.card F : ℝ) + 1) * Fintype.card F else 0 := by
  have hdot := dot a hpm hcol horth
  have hrs := rowsum a hrow hcol horth
  obtain ⟨u1, k⟩ := p
  obtain ⟨u2, l⟩ := p'
  rw [Fintype.sum_prod_type]
  -- mixed case, used twice
  have mixed : ∀ (k s l : F),
      ∑ u : Option F, ∑ t : F, blk a (none, k) (u, t) * blk a (some s, l) (u, t) = 0 := by
    intro k s l
    rw [Fintype.sum_option]
    simp only [blk, hcol, one_mul]
    rw [hrs s]
    have : ∀ i : F, ∑ t, a (some k) (some i) * a (some (i * s + l)) (some t)
        = - a (some k) (some i) := by
      intro i
      rw [← Finset.mul_sum, hrs]; ring
    simp only [this, Finset.sum_neg_distrib, hrs k]
    ring
  cases u1 with
  | none =>
    cases u2 with
    | none =>
      simp only [blk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      by_cases hkl : k = l
      · subst hkl
        simp [sq_one (hpm _ _), Fintype.card_option]
        ring
      · rw [horth _ _ (by simpa using hkl)]
        simp [hkl]
    | some s =>
      rw [mixed]; simp
  | some r =>
    cases u2 with
    | none =>
      have := mixed l r k
      rw [show (∑ u : Option F, ∑ t : F, blk a (some r, k) (u, t) * blk a (none, l) (u, t))
          = ∑ u : Option F, ∑ t : F, blk a (none, l) (u, t) * blk a (some r, k) (u, t) by
        simp only [mul_comm], this]
      simp
    | some s =>
      rw [Fintype.sum_option]
      simp only [blk]
      rw [hdot r s]
      simp only [hdot]
      by_cases hrs' : r = s
      · subst hrs'
        by_cases hkl : k = l
        · subst hkl
          simp
          ring
        · have : ∀ i : F, ¬ (i * r + k = i * r + l) := fun i h => hkl (add_left_cancel h)
          simp [this, hkl]
      · set i0 : F := (l - k) / (r - s)
        have hne : r - s ≠ 0 := sub_ne_zero.mpr hrs'
        have hP : ∀ i : F, (i * r + k = i * s + l) ↔ i = i0 := by
          intro i
          constructor
          · intro h
            rw [eq_div_iff hne]; linear_combination h
          · intro h
            have hc := div_mul_cancel₀ (l - k) hne
            rw [h]; linear_combination hc
        have hite : ∀ i : F, (if i * r + k = i * s + l then (Fintype.card F : ℝ) else -1)
            = -1 + (if i = i0 then (Fintype.card F : ℝ) + 1 else 0) := by
          intro i
          by_cases h : i = i0
          · rw [if_pos ((hP i).2 h), if_pos h]; ring
          · rw [if_neg (fun h' => h ((hP i).1 h')), if_neg h]; ring
        simp only [hite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul]
        have : ¬ ((some r, k) : Option F × F) = (some s, l) := by
          intro h; exact hrs' (Option.some_injective _ (Prod.ext_iff.1 h).1)
        rw [if_neg this, if_neg hrs']
        ring

lemma blk_pm (hpm : ∀ x y, a x y = 1 ∨ a x y = -1) (p z : Option F × F) :
    blk a p z = 1 ∨ blk a p z = -1 := by
  unfold blk
  split <;> exact hpm _ _

end

/-- The construction: from a normalized ±1 matrix indexed by `Option F` with orthogonal rows,
a ±1 matrix of order `q (q + 1)` with orthogonal columns. -/
theorem build (q : ℕ) (hcard : Fintype.card F = q) (a : Option F → Option F → ℝ)
    (hpm : ∀ x y, a x y = 1 ∨ a x y = -1) (hrow : ∀ y, a none y = 1)
    (hcol : ∀ x, a x none = 1) (horth : ∀ x x', x ≠ x' → ∑ y, a x y * a x' y = 0) :
    ∃ M : Matrix (Fin (q * (q + 1))) (Fin (q * (q + 1))) ℝ,
      (∀ i j, M i j ∈ ({1, -1} : Finset ℝ)) ∧ M.transpose * M = ↑(q * (q + 1)) := by
  have hc : Fintype.card (Option F × F) = q * (q + 1) := by
    simp [Fintype.card_prod, Fintype.card_option, hcard]; ring
  let e : Fin (q * (q + 1)) ≃ Option F × F := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨Matrix.of fun i j => blk a (e j) (e i), ?_, ?_⟩
  · intro i j
    rcases blk_pm a hpm (e j) (e i) with h | h <;> simp [h]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.natCast_apply]
    rw [Equiv.sum_comp e (fun z => blk a (e i) z * blk a (e j) z), orth a hpm hrow hcol horth]
    simp only [e.injective.eq_iff, hcard]
    split_ifs <;> push_cast <;> ring

/-- Normalization: a ±1 matrix of order `q + 1` with orthogonal columns gives normalized data. -/
theorem from_hadamard (q : ℕ) (hcard : Fintype.card F = q)
    (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (hA1 : ∀ i j, A i j ∈ ({1, -1} : Finset ℝ))
    (hA2 : A.transpose * A = ↑(q + 1)) :
    ∃ M : Matrix (Fin (q * (q + 1))) (Fin (q * (q + 1))) ℝ,
      (∀ i j, M i j ∈ ({1, -1} : Finset ℝ)) ∧ M.transpose * M = ↑(q * (q + 1)) := by
  have hg : Fintype.card (Option F) = q + 1 := by simp [Fintype.card_option, hcard]
  let g : Option F ≃ Fin (q + 1) := Fintype.equivFinOfCardEq hg
  let r : Option F → Option F → ℝ := fun x y => A (g y) (g x)
  have hrpm : ∀ x y, r x y = 1 ∨ r x y = -1 := by
    intro x y; have := hA1 (g y) (g x); simpa using this
  have hrorth : ∀ x x', x ≠ x' → ∑ y, r x y * r x' y = 0 := by
    intro x x' hxx
    have h := congrFun (congrFun hA2 (g x)) (g x')
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.natCast_apply,
      g.injective.eq_iff, if_neg hxx] at h
    rw [Nat.cast_zero] at h
    rw [← h]
    exact Equiv.sum_comp g (fun j => A j (g x) * A j (g x'))
  let a : Option F → Option F → ℝ := fun x y => r x y * r x none * r none y * r none none
  have hpm : ∀ x y, a x y = 1 ∨ a x y = -1 := fun x y =>
    pm_mul (pm_mul (pm_mul (hrpm x y) (hrpm x none)) (hrpm none y)) (hrpm none none)
  have hrow : ∀ y, a none y = 1 := by
    intro y
    have h1 := sq_one (hrpm none y); have h2 := sq_one (hrpm none none)
    calc a none y = (r none y * r none y) * (r none none * r none none) := by
          simp only [a]; ring
      _ = 1 := by rw [h1, h2]; ring
  have hcol : ∀ x, a x none = 1 := by
    intro x
    have h1 := sq_one (hrpm x none); have h2 := sq_one (hrpm none none)
    calc a x none = (r x none * r x none) * (r none none * r none none) := by
          simp only [a]; ring
      _ = 1 := by rw [h1, h2]; ring
  have horth : ∀ x x', x ≠ x' → ∑ y, a x y * a x' y = 0 := by
    intro x x' hxx
    have hterm : ∀ y, a x y * a x' y
        = (r x none * r x' none * (r none none * r none none)) * (r x y * r x' y) := by
      intro y
      have h1 := sq_one (hrpm none y)
      calc a x y * a x' y
          = (r x none * r x' none * (r none none * r none none)) * (r x y * r x' y)
            * (r none y * r none y) := by simp only [a]; ring
        _ = _ := by rw [h1, mul_one]
    simp only [hterm, ← Finset.mul_sum, hrorth x x' hxx, mul_zero]
  exact build q hcard a hpm hrow hcol horth

end ScarpisDok

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro q hq ⟨A, hA1, hA2⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have := Fact.mk hp'
  classical
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk.ne'
  exact ScarpisDok.from_hadamard (F := GaloisField p k) (p ^ k) hcard A hA1 hA2
