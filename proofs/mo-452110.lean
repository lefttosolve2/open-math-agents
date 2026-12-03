import OMAStatements.S_mo_452110

namespace OMA.P_mo_452110
open OMA.S_mo_452110

private lemma cauchy_det_ne_zero {K : Type*} [Field K] :
    ∀ (k : ℕ) (a b : Fin k → K), Function.Injective a → Function.Injective b →
      (∀ i j, a i ≠ b j) →
      (Matrix.of fun i j : Fin k => (a i - b j)⁻¹).det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro a b _ _ _
    simp
  | succ k ih =>
    intro a b ha hb hab
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun i j => (a i - b j)⁻¹
    -- Subtract row 0 from rows i.succ, then subtract (col 0) scaled so col 0 below (0,0) is 0!
    -- Even cleaner: M.det ≠ 0 ↔ ∀ c : Fin (k+1) → K, (∀ i, ∑ j, c j / (a i - b j) = 0) → c = 0!
    -- Wait: ∑ j, c j / (a i - b j) = P(a i) / ∏ j (a i - b j) where deg P ≤ k!
    -- Since P vanishes at k + 1 distinct points a 0, ..., a k, P = 0!
    -- Evaluating P at b j gives c j * ∏_{l ≠ j} (b j - b l) = 0 → c j = 0!!
    -- OH!! THAT DOESN'T EVEN NEED INDUCTION!!
    have hmulVec_inj : ∀ c : Fin (k + 1) → K, M.mulVec c = 0 → c = 0 := by
      intro c hc
      let P : Polynomial K := ∑ j : Fin (k + 1),
        Polynomial.C (c j) * ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b l))
      have hdeg : P.natDegree < k + 1 := by
        have hle : P.natDegree ≤ k := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          have h1 : ∑ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b l)).natDegree = k := by
            simp
          omega
        omega
      have hroot : ∀ i : Fin (k + 1), P.eval (a i) = 0 := by
        intro i
        have hci := congrFun hc i
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hci
        have hprod_ne : ∏ l : Fin (k + 1), (a i - b l) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hab i l)
        have hP_eval : P.eval (a i) =
            (∏ l : Fin (k + 1), (a i - b l)) * ∑ j : Fin (k + 1), (a i - b j)⁻¹ * c j := by
          dsimp only [P]
          rw [Polynomial.eval_finset_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_sub, Polynomial.eval_X]
          have hsplit : ∏ l : Fin (k + 1), (a i - b l) =
              (a i - b j) * ∏ l ∈ Finset.univ.erase j, (a i - b l) :=
            (Finset.mul_prod_erase Finset.univ (fun l => a i - b l) (Finset.mem_univ j)).symm
          rw [hsplit]
          have hne : a i - b j ≠ 0 := sub_ne_zero.mpr (hab i j)
          field_simp [hne]
        rw [hP_eval, hci, mul_zero]
      have hP0 : P = 0 := by
        classical
        by_contra hne
        have hsub : (Finset.univ.image a : Finset K) ⊆ P.roots.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
          exact hroot i
        have hcard1 : (Finset.univ.image a).card = k + 1 := by
          rw [Finset.card_image_of_injective _ ha, Finset.card_fin]
        have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
          (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
        have hle := Finset.card_le_card hsub
        omega
      ext j
      have hev := congrArg (Polynomial.eval (b j)) hP0
      rw [Polynomial.eval_zero] at hev
      dsimp only [P] at hev
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single j] at hev
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X] at hev
        have hne : ∏ l ∈ Finset.univ.erase j, (b j - b l) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr (fun h =>
            (Finset.mem_erase.mp hl).1 (hb h).symm)
        exact (mul_eq_zero.mp hev).resolve_right hne
      · intro j' _ hj'
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X]
        have hmem : j ∈ Finset.univ.erase j' := Finset.mem_erase.mpr ⟨hj'.symm, Finset.mem_univ j⟩
        rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    intro hdet
    obtain ⟨c, hc0, hcmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hc0 (hmulVec_inj c hcmul)

theorem solution :
    ∀ {K : Type*} [Field K] [Infinite K] (m n : ℕ),
      ∃ A : Matrix (Fin m) (Fin n) K,
        ∀ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
          (A.submatrix rows cols).det ≠ 0 := by
  intro K _ _ m n
  -- Cleaner: Infinite.natEmbedding K : ℕ ↪ K!
  let emb : ℕ ↪ K := Infinite.natEmbedding K
  let a : Fin m → K := fun i => emb i.val
  let b : Fin n → K := fun j => emb (m + j.val)
  refine ⟨Matrix.of fun i j => (a i - b j)⁻¹, fun k rows cols => ?_⟩
  exact cauchy_det_ne_zero k (a ∘ rows) (b ∘ cols)
    (fun x y h => rows.injective (Fin.ext (emb.injective h)))
    (fun x y h => cols.injective (Fin.ext (by
      have := emb.injective h; omega)))
    (fun i j h => by
      have h1 := emb.injective h
      have h2 := (rows i).isLt
      omega)

end OMA.P_mo_452110

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := OMA.P_mo_452110.solution
