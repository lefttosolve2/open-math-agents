import OMAStatements.S_mo_414650

-- Credit: @Oceanswave

/-!
Proof of `mo-414650`: Given any `A : OrthogonalTernary (n + 1)`, multiplying each column `j`
with `A 0 j = -1` by `-1` yields an equivalent orthogonal ternary matrix `B` whose first row has
entries in `{0, 1}`. Such matrices inject into
`(Fin (n + 1) → Fin 2) × (Fin n → Fin (n + 1) → Fin 3)`, which has cardinality
`2 ^ (n + 1) * 3 ^ (n * (n + 1))`, and they surject onto `Quot (@SignedPermutation (n + 1))`.
-/

open OMA.S_mo_414650

private def enc2 (x : ℚ) : Fin 2 := if x = 0 then 0 else 1

private def enc3 (x : ℚ) : Fin 3 := if x = 0 then 0 else if x = 1 then 1 else 2

private lemma enc2_inj {x y : ℚ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : enc2 x = enc2 y) : x = y := by
  have h0 : enc2 0 = 0 := by unfold enc2; rw [if_pos rfl]
  have h1 : enc2 1 = 1 := by unfold enc2; rw [if_neg (by norm_num)]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · rw [h0, h1] at h; exact absurd h (by decide)
  · rw [h1, h0] at h; exact absurd h (by decide)
  · rfl

private lemma enc3_inj {x y : ℚ} (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1)
    (h : enc3 x = enc3 y) : x = y := by
  have hm : enc3 (-1) = 2 := by unfold enc3; rw [if_neg (by norm_num), if_neg (by norm_num)]
  have h0 : enc3 0 = 0 := by unfold enc3; rw [if_pos rfl]
  have h1 : enc3 1 = 1 := by unfold enc3; rw [if_neg (by norm_num), if_pos rfl]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · rfl
  · rw [hm, h0] at h; exact absurd h (by decide)
  · rw [hm, h1] at h; exact absurd h (by decide)
  · rw [h0, hm] at h; exact absurd h (by decide)
  · rfl
  · rw [h0, h1] at h; exact absurd h (by decide)
  · rw [h1, hm] at h; exact absurd h (by decide)
  · rw [h1, h0] at h; exact absurd h (by decide)
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  let S := {B : OrthogonalTernary (n + 1) // ∀ j, B.val 0 j = 0 ∨ B.val 0 j = 1}
  let T := (Fin (n + 1) → Fin 2) × (Fin n → Fin (n + 1) → Fin 3)
  let encode : S → T := fun B =>
    (fun j => enc2 (B.val.val 0 j), fun i j => enc3 (B.val.val i.succ j))
  have henc : Function.Injective encode := by
    intro B₁ B₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact enc2_inj (B₁.prop j) (B₂.prop j) (congrFun h1 j)
    · exact enc3_inj (B₁.val.prop.1 i'.succ j) (B₂.val.prop.1 i'.succ j)
        (congrFun (congrFun h2 i') j)
  have hfinS : Finite S := Finite.of_injective encode henc
  have hsurj : Function.Surjective (fun B : S => Quot.mk (@SignedPermutation (n + 1)) B.val) := by
    intro q
    obtain ⟨A, rfl⟩ := Quot.exists_rep q
    let t : Fin (n + 1) → ℚ := fun j => if A.val 0 j = -1 then -1 else 1
    have ht : ∀ j, t j = 1 ∨ t j = -1 := fun j => by
      dsimp only [t]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have htsq : ∀ j, t j * t j = 1 := fun j => by
      rcases ht j with h | h <;> (rw [h]; norm_num)
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := A.val * Matrix.diagonal t
    have hM1 : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1 := fun i j => by
      show (A.val * Matrix.diagonal t) i j = -1 ∨ (A.val * Matrix.diagonal t) i j = 0 ∨
        (A.val * Matrix.diagonal t) i j = 1
      rw [Matrix.mul_diagonal]
      rcases A.prop.1 i j with hA | hA | hA <;> rcases ht j with htj | htj <;>
        (rw [hA, htj]; norm_num)
    have hM2 : M.det ≠ 0 := by
      show (A.val * Matrix.diagonal t).det ≠ 0
      rw [Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero A.prop.2.1 (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      rcases ht j with h | h <;> (rw [h]; norm_num)
    have hM3 : ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := fun i j hij => by
      have hterm : ∀ k, M i k * M j k = A.val i k * A.val j k := fun k => by
        show (A.val * Matrix.diagonal t) i k * (A.val * Matrix.diagonal t) j k = _
        rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
        calc A.val i k * t k * (A.val j k * t k)
          _ = A.val i k * A.val j k * (t k * t k) := by ring
          _ = A.val i k * A.val j k := by rw [htsq k, mul_one]
      simp_rw [hterm]
      exact A.prop.2.2 i j hij
    let B : OrthogonalTernary (n + 1) := ⟨M, hM1, hM2, hM3⟩
    have hB0 : ∀ j, B.val 0 j = 0 ∨ B.val 0 j = 1 := fun j => by
      show (A.val * Matrix.diagonal t) 0 j = 0 ∨ (A.val * Matrix.diagonal t) 0 j = 1
      rw [Matrix.mul_diagonal]
      dsimp only [t]
      rcases A.prop.1 0 j with hA | hA | hA
      · rw [hA, if_pos rfl]; norm_num
      · rw [hA, if_neg (by norm_num)]; norm_num
      · rw [hA, if_neg (by norm_num)]; norm_num
    refine ⟨⟨B, hB0⟩, (Quot.sound ?_).symm⟩
    refine ⟨1, 1, fun _ => 1, t, fun _ => Or.inl rfl, ht, fun i j => ?_⟩
    show (A.val * Matrix.diagonal t) i j =
      1 * A.val ((1 : Equiv.Perm (Fin (n + 1))) i) ((1 : Equiv.Perm (Fin (n + 1))) j) * t j
    rw [Matrix.mul_diagonal, Equiv.Perm.one_apply, Equiv.Perm.one_apply, one_mul]
  have h1 : Nat.card (Quot (@SignedPermutation (n + 1))) ≤ Nat.card S :=
    Nat.card_le_card_of_surjective _ hsurj
  have h2 : Nat.card S ≤ Nat.card T :=
    Nat.card_le_card_of_injective encode henc
  have h3 : Nat.card T = 2 ^ (n + 1) * 3 ^ (n * (n + 1)) := by
    rw [Nat.card_eq_fintype_card]
    simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, mul_comm (n + 1) n]
  exact (h1.trans h2).trans_eq h3
