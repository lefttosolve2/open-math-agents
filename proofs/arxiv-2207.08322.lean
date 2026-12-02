import OMAStatements.S_arxiv_2207_08322

/-!
Proof of OMA.S_arxiv_2207_08322.main.

A matrix `!![a, b; c, α - a]` has trace `α`; it is invertible iff `bc ≠ a(α - a)`. The number of
`(b, c)` with `bc = t` is `(q - 1) + [t = 0] q` over a field with `q` elements, and `a(α - a) = 0`
has one root if `α = 0` and two otherwise. Hence `#C = q³ − q² + q − q·#{a : a(α−a) = 0}`.
-/

namespace OMA.P_arxiv_2207_08322

open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma countN (t : F) :
    ((univ : Finset (F × F)).filter (fun p => p.1 * p.2 = t)).card =
      (Fintype.card F - 1) + (if t = 0 then Fintype.card F else 0) := by
  rw [card_filter, Fintype.sum_prod_type]
  have h : ∀ b : F, (∑ c : F, if b * c = t then 1 else 0) =
      if b = 0 then (if t = 0 then Fintype.card F else 0) else 1 := by
    intro b
    by_cases hb : b = 0
    · subst hb
      by_cases ht : t = 0
      · simp [ht, eq_comm]
      · simp [ht, Ne.symm ht]
    · rw [if_neg hb]
      have : ∀ c : F, (b * c = t) ↔ c = t / b := by
        intro c; constructor
        · intro h; field_simp; rw [← h]; ring
        · intro h; rw [h]; field_simp
      simp only [this, sum_ite_eq', mem_univ, if_true]
  rw [Fintype.sum_congr _ _ h, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  have h1 : (univ.filter fun b : F => b = 0).card = 1 := by
    rw [filter_eq' univ 0]; simp
  have h2 : (univ.filter fun b : F => ¬ b = 0).card = Fintype.card F - 1 := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), h1, card_univ]
  rw [h1, h2]; ring

lemma countZ (α : F) :
    ((univ : Finset F).filter (fun a => a * (α - a) = 0)).card = if α = 0 then 1 else 2 := by
  have : (univ.filter fun a : F => a * (α - a) = 0) = {0, α} := by
    ext a; simp [sub_eq_zero, eq_comm]
  rw [this]
  split_ifs with h
  · simp [h]
  · rw [card_insert_of_notMem (by simpa [eq_comm] using h)]; simp

/-- quadruples (a,b,c,d) ↔ matrices -/
def quadEquiv : Matrix (Fin 2) (Fin 2) F ≃ F × F × F × F where
  toFun A := (A 0 0, A 0 1, A 1 0, A 1 1)
  invFun x := !![x.1, x.2.1; x.2.2.1, x.2.2.2]
  left_inv A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv x := by simp

lemma countGL (α : F) :
    (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) F //
        Matrix.trace (M : Matrix (Fin 2) (Fin 2) F) = α} : ℤ) =
      (Fintype.card F : ℤ) ^ 3 - (Fintype.card F : ℤ) ^ 2 + Fintype.card F -
        Fintype.card F * (if α = 0 then 1 else 2) := by
  classical
  have e1 : {M : Matrix.GeneralLinearGroup (Fin 2) F //
        Matrix.trace (M : Matrix (Fin 2) (Fin 2) F) = α} ≃
      {x : F × F × F // ¬ x.2.1 * x.2.2 = x.1 * (α - x.1)} :=
    { toFun := fun M => ⟨((M.1 : Matrix (Fin 2) (Fin 2) F) 0 0, (M.1 : Matrix (Fin 2) (Fin 2) F) 0 1,
          (M.1 : Matrix (Fin 2) (Fin 2) F) 1 0), by
        have hd : (M.1 : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
          ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit M.1)).ne_zero
        have ht := M.2
        rw [Matrix.det_fin_two] at hd
        rw [Matrix.trace_fin_two] at ht
        intro h
        apply hd
        have : (M.1 : Matrix (Fin 2) (Fin 2) F) 1 1 = α - (M.1 : Matrix (Fin 2) (Fin 2) F) 0 0 := by linear_combination ht
        rw [this, h]; ring⟩
      invFun := fun x => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
          !![x.1.1, x.1.2.1; x.1.2.2, α - x.1.1] (by
            rw [Matrix.det_fin_two_of]; intro h; apply x.2; linear_combination -h), by
          simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two]⟩
      left_inv := fun M => by
        apply Subtype.ext; apply Matrix.GeneralLinearGroup.ext; intro i j
        have ht := M.2
        simp only [Matrix.trace_fin_two] at ht
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, ← ht]
      right_inv := fun x => by
        apply Subtype.ext
        simp [Matrix.GeneralLinearGroup.mkOfDetNeZero] }
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- count triples
  have hsum : ((univ : Finset (F × F × F)).filter
      (fun x => ¬ x.2.1 * x.2.2 = x.1 * (α - x.1))).card =
      ∑ a : F, ((univ : Finset (F × F)).filter (fun p => ¬ p.1 * p.2 = a * (α - a))).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [card_filter, Fintype.sum_prod_type]
  rw [hsum]
  have hN : ∀ a : F, (((univ : Finset (F × F)).filter
      (fun p => ¬ p.1 * p.2 = a * (α - a))).card : ℤ) =
      (Fintype.card F : ℤ) ^ 2 - ((Fintype.card F : ℤ) - 1) -
        (if a * (α - a) = 0 then (Fintype.card F : ℤ) else 0) := by
    intro a
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (F × F)))
      (p := fun p => p.1 * p.2 = a * (α - a))
    rw [countN, card_univ, Fintype.card_prod] at h1
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    split_ifs at h1 ⊢ <;> (zify [hpos] at h1; linear_combination h1)
  push_cast
  rw [Fintype.sum_congr _ _ hN, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const,
    card_univ, sum_ite, sum_const_zero, add_zero, sum_const]
  have hz := countZ α
  rw [hz]
  simp only [nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

end OMA.P_arxiv_2207_08322

open OMA.P_arxiv_2207_08322 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08322.main := by
  intro ℓ hℓ _ α
  haveI := Fact.mk hℓ
  have h := countGL (F := ZMod ℓ) (α : ZMod ℓ)
  rw [ZMod.card] at h
  constructor
  · intro hα
    have hne : (α : ZMod ℓ) ≠ 0 := fun h0 => hα ((ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ).1 h0)
    rw [h, if_neg hne]; ring
  · intro hα
    have h0 : (α : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ).2 hα
    rw [h, if_pos h0]; ring
