import OMAStatements.S_mo_335021
import Mathlib

-- Problem: mo-335021
-- Upstream: https://mathoverflow.net/questions/335021
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_335021

open Matrix OMA.S_mo_335021

private def blocks {a b c d e f : Type*}
    (A : Matrix a d ℝ) (B : Matrix a e ℝ) (C : Matrix a f ℝ)
    (D : Matrix b d ℝ) (E : Matrix b e ℝ) (F : Matrix b f ℝ)
    (G : Matrix c d ℝ) (H : Matrix c e ℝ) (J : Matrix c f ℝ) :
    Matrix (a ⊕ (b ⊕ c)) (d ⊕ (e ⊕ f)) ℝ :=
  fromBlocks A
    (Matrix.of fun i => Sum.elim (B i) (C i))
    (Matrix.of fun i k => Sum.elim (fun j => D j k) (fun j => G j k) i)
    (fromBlocks E F H J)

private theorem blocks_mul {a b c d e f g h j : Type*}
    [Fintype d] [Fintype e] [Fintype f]
    (A : Matrix a d ℝ) (B : Matrix a e ℝ) (C : Matrix a f ℝ)
    (D : Matrix b d ℝ) (E : Matrix b e ℝ) (F : Matrix b f ℝ)
    (G : Matrix c d ℝ) (H : Matrix c e ℝ) (J : Matrix c f ℝ)
    (A' : Matrix d g ℝ) (B' : Matrix d h ℝ) (C' : Matrix d j ℝ)
    (D' : Matrix e g ℝ) (E' : Matrix e h ℝ) (F' : Matrix e j ℝ)
    (G' : Matrix f g ℝ) (H' : Matrix f h ℝ) (J' : Matrix f j ℝ) :
    blocks A B C D E F G H J * blocks A' B' C' D' E' F' G' H' J' =
      blocks (A * A' + B * D' + C * G') (A * B' + B * E' + C * H')
        (A * C' + B * F' + C * J')
        (D * A' + E * D' + F * G') (D * B' + E * E' + F * H')
        (D * C' + E * F' + F * J')
        (G * A' + H * D' + J * G') (G * B' + H * E' + J * H')
        (G * C' + H * F' + J * J') := by
  ext (i | (i | i)) (k | (k | k)) <;>
    simp [blocks, Matrix.mul_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]

private theorem blocks_transpose {a b c d e f : Type*}
    (A : Matrix a d ℝ) (B : Matrix a e ℝ) (C : Matrix a f ℝ)
    (D : Matrix b d ℝ) (E : Matrix b e ℝ) (F : Matrix b f ℝ)
    (G : Matrix c d ℝ) (H : Matrix c e ℝ) (J : Matrix c f ℝ) :
    (blocks A B C D E F G H J).transpose =
      blocks A.transpose D.transpose G.transpose B.transpose E.transpose H.transpose
        C.transpose F.transpose J.transpose := by
  ext (i | (i | i)) (k | (k | k)) <;> rfl

private theorem blocks_one {a b c : Type*} [DecidableEq a] [DecidableEq b] [DecidableEq c] :
    blocks (1 : Matrix a a ℝ) 0 0 0 (1 : Matrix b b ℝ) 0 0 0 (1 : Matrix c c ℝ) = 1 := by
  ext (i | (i | i)) (k | (k | k)) <;> simp [blocks, Matrix.one_apply, Sum.elim_inl, Sum.elim_inr]

private theorem split (m r : ℕ)
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin r) ℝ)
    (D D_inv E : Matrix (Fin r) (Fin r) ℝ)
    (hE : E.transpose = E) (hD : D * D_inv = 1) (hDi : D_inv * D = 1) :
    (∃ P P_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
      P * P_inv = 1 ∧ P_inv * P = 1 ∧
      P.transpose * coisotropicBlockMatrix A C D E * P = hyperbolicSplitMatrix A) ∧
    (∃ Q Q_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
      Q * Q_inv = 1 ∧ Q_inv * Q = 1 ∧
      Q.transpose * coisotropicBlockMatrix A C D E * Q = signedDiagSplitMatrix A) := by
  let X := -C.transpose
  let Y := (-(1 / 2) : ℝ) • E
  let I := (1 : Matrix (Fin r) (Fin r) ℝ)
  let P := blocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
    (D_inv.transpose * X) D_inv.transpose (D_inv.transpose * Y) 0 0 I
  let P_inv := blocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
    (-X) D.transpose (-Y) 0 0 I
  have htD : D_inv.transpose * D.transpose = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hD
  have htDi : D.transpose * D_inv.transpose = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hDi
  have hp : P * P_inv = 1 := by
    simp [P, P_inv, I, blocks_mul, blocks_one, htD]
  have hpi : P_inv * P = 1 := by
    simp [P, P_inv, I, blocks_mul, blocks_one, ← Matrix.mul_assoc, htDi]
  have hm : coisotropicBlockMatrix A C D E = blocks A 0 C 0 0 D C.transpose D.transpose E := by
    ext (i | (i | i)) (k | (k | k)) <;> rfl
  have hh : hyperbolicSplitMatrix A = blocks A 0 0 0 0 I 0 I 0 := by
    ext (i | (i | i)) (k | (k | k)) <;> rfl
  have hmp : coisotropicBlockMatrix A C D E * P =
      blocks A 0 C 0 0 D 0 I (Y + E) := by
    simp [hm, P, I, blocks_mul, ← Matrix.mul_assoc, htDi, X]
  have hy : Y.transpose = Y := by simp [Y, hE]
  have hy' : Y + (Y + E) = 0 := by
    dsimp [Y]
    module
  have hcong : P.transpose * coisotropicBlockMatrix A C D E * P = hyperbolicSplitMatrix A := by
    rw [mul_assoc, hmp, hh]
    simp [P, I, blocks_transpose, blocks_mul, Matrix.transpose_mul, Matrix.mul_assoc, hDi, X, hy, hy']
  refine ⟨⟨P, P_inv, hp, hpi, hcong⟩, ?_⟩
  let T := blocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 0 I I 0 I (-I)
  let U := blocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
    0 ((1 / 2 : ℝ) • I) ((1 / 2 : ℝ) • I) 0 ((1 / 2 : ℝ) • I) (-(1 / 2 : ℝ) • I)
  have hu : (2 : ℝ)⁻¹ • I + (2 : ℝ)⁻¹ • I = I := by module
  change (2 : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) + (2 : ℝ)⁻¹ • 1 = 1 at hu
  have htu : T * U = 1 := by
    simp [T, U, I, blocks_mul, blocks_one, Matrix.mul_smul, hu]
  have hut : U * T = 1 := by
    simp [T, U, I, blocks_mul, blocks_one, hu]
  have hd : signedDiagSplitMatrix A = blocks A 0 0 0 (2 • I) 0 0 0 (-(2 • I)) := by
    ext (i | (i | i)) (k | (k | k)) <;> rfl
  have ht : T.transpose * hyperbolicSplitMatrix A * T = signedDiagSplitMatrix A := by
    simp [T, hh, hd, I, blocks_transpose, blocks_mul, two_smul]
  refine ⟨P * T, U * P_inv, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc T, htu, one_mul, hp]
  · rw [mul_assoc, ← mul_assoc P_inv, hpi, one_mul, hut]
  · calc
      (P * T).transpose * coisotropicBlockMatrix A C D E * (P * T) =
          T.transpose * (P.transpose * coisotropicBlockMatrix A C D E * P) * T := by
        simp [Matrix.transpose_mul, mul_assoc]
      _ = signedDiagSplitMatrix A := by rw [hcong, ht]

private theorem hyperbolic_injective (r : ℕ) (v : Fin r ⊕ Fin r → ℝ)
    (hv : (fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
      (1 : Matrix (Fin r) (Fin r) ℝ) 0).mulVec v = 0) : v = 0 := by
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, one_mulVec, one_mulVec, zero_add, add_zero] at hv
  funext i
  cases i with
  | inl i => exact congrFun hv (Sum.inr i)
  | inr i => exact congrFun hv (Sum.inl i)

private theorem symp_add_left {n : ℕ} (u v w : Fin n → ℝ × ℝ) :
    stdSympForm n (u + v) w = stdSympForm n u w + stdSympForm n v w := by
  simp only [stdSympForm, ← Finset.sum_add_distrib, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem symp_add_right {n : ℕ} (u v w : Fin n → ℝ × ℝ) :
    stdSympForm n u (v + w) = stdSympForm n u v + stdSympForm n u w := by
  simp only [stdSympForm, ← Finset.sum_add_distrib, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem symp_neg_left {n : ℕ} (u v : Fin n → ℝ × ℝ) :
    stdSympForm n (-u) v = -stdSympForm n u v := by
  simp only [stdSympForm, ← Finset.sum_neg_distrib, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem symp_neg_right {n : ℕ} (u v : Fin n → ℝ × ℝ) :
    stdSympForm n u (-v) = -stdSympForm n u v := by
  simp only [stdSympForm, ← Finset.sum_neg_distrib, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem symp_skew {n : ℕ} (u v : Fin n → ℝ × ℝ) :
    stdSympForm n u v = -stdSympForm n v u := by
  simp only [stdSympForm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem wall_symmetries (n : ℕ) (A B C : Set (Fin n → ℝ × ℝ))
    (hA : IsSympIsotropic A) (hB : IsSympIsotropic B) (hC : IsSympIsotropic C)
    (t₁ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ))
    (ht₁ : t₁ ∈ wallTripleSpace A B C)
    (t₂ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ))
    (ht₂ : t₂ ∈ wallTripleSpace A B C) :
    wallForm n t₁ t₂ = wallForm n t₂ t₁ ∧
    stdSympForm n t₁.1 t₂.2.1 = stdSympForm n t₁.2.1 t₂.2.2 ∧
    stdSympForm n t₁.2.1 t₂.2.2 = stdSympForm n t₁.2.2 t₂.1 ∧
    wallForm n (t₁.2.1, t₁.1, t₁.2.2) (t₂.2.1, t₂.1, t₂.2.2) = -wallForm n t₁ t₂ := by
  rcases ht₁ with ⟨ha₁, hb₁, hc₁, hs₁⟩
  rcases ht₂ with ⟨ha₂, hb₂, hc₂, hs₂⟩
  have third (t : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ))
      (hs : ∀ i : Fin n, (t.1 i).1 + (t.2.1 i).1 + (t.2.2 i).1 = 0 ∧
        (t.1 i).2 + (t.2.1 i).2 + (t.2.2 i).2 = 0) : t.2.2 = -(t.1 + t.2.1) := by
    funext i
    apply Prod.ext
    · change (t.2.2 i).1 = -((t.1 i).1 + (t.2.1 i).1)
      linarith [(hs i).1]
    · change (t.2.2 i).2 = -((t.1 i).2 + (t.2.1 i).2)
      linarith [(hs i).2]
  have aa := hA _ ha₁ _ ha₂
  have bb := hB _ hb₁ _ hb₂
  have cc := hC _ hc₁ _ hc₂
  rw [third t₁ hs₁, third t₂ hs₂, symp_neg_left, symp_neg_right, neg_neg,
    symp_add_left, symp_add_right, symp_add_right, aa, bb, zero_add, add_zero] at cc
  have hab : stdSympForm n t₁.1 t₂.2.1 = -stdSympForm n t₁.2.1 t₂.1 := by linarith
  have hbc : stdSympForm n t₁.2.1 t₂.2.2 = -stdSympForm n t₁.2.1 t₂.1 := by
    rw [third t₂ hs₂, symp_neg_right, symp_add_right, bb, add_zero]
  have hca : stdSympForm n t₁.2.2 t₂.1 = -stdSympForm n t₁.2.1 t₂.1 := by
    rw [third t₁ hs₁, symp_neg_left, symp_add_left, aa, zero_add]
  refine ⟨?_, hab.trans hbc.symm, hbc.trans hca.symm, ?_⟩
  · exact hab.trans (symp_skew t₂.1 t₁.2.1).symm
  · change stdSympForm n t₁.2.1 t₂.1 = -stdSympForm n t₁.1 t₂.2.1
    rw [hab, neg_neg]

private theorem symp_fin_one (u v : Fin 1 → ℝ × ℝ) :
    stdSympForm 1 u v = (u 0).1 * (v 0).2 - (u 0).2 * (v 0).1 := by
  simp [stdSympForm]

end OMA.Aux_mo_335021

open OMA.S_mo_335021 OMA.Aux_mo_335021 in
theorem OMA.solution : type_of% @OMA.S_mo_335021.main := by
  refine ⟨?_, hyperbolic_injective, wall_symmetries, ?_⟩
  · intro m r A C D D_inv E _ hE hD hDi
    exact split m r A C D D_inv E hE hD hDi
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv
      change (u 0).2 = 0 at hu
      change (v 0).2 = 0 at hv
      simp [symp_fin_one, hu, hv]
    · intro u hu v hv
      change (u 0).1 = 0 at hu
      change (v 0).1 = 0 at hv
      simp [symp_fin_one, hu, hv]
    · intro u hu v hv
      change (u 0).1 = (u 0).2 at hu
      change (v 0).1 = (v 0).2 at hv
      simp [symp_fin_one, hu, hv]
    · refine ⟨(fun _ => (1, 0), fun _ => (0, 1), fun _ => (-1, -1)), ?_, ?_⟩
      · simp [wallTripleSpace]
      · simp [wallForm, symp_fin_one]
    · intro t ht hn
      rcases ht with ⟨ha, hb, hc, hsum⟩
      change (t.1 0).2 = 0 at ha
      change (t.2.1 0).1 = 0 at hb
      change (t.2.2 0).1 = (t.2.2 0).2 at hc
      have hx : (t.1 0).1 = -(t.2.2 0).1 := by linarith [(hsum 0).1]
      have hy : (t.2.1 0).2 = -(t.2.2 0).1 := by linarith [(hsum 0).2]
      simp only [wallForm, symp_fin_one, ha, zero_mul, sub_zero, hx, hy]
      nlinarith [sq_pos_of_ne_zero hn]
    · intro t ht hn
      rcases ht with ⟨hb, ha, hc, hsum⟩
      change (t.1 0).1 = 0 at hb
      change (t.2.1 0).2 = 0 at ha
      change (t.2.2 0).1 = (t.2.2 0).2 at hc
      have hx : (t.2.1 0).1 = -(t.2.2 0).1 := by linarith [(hsum 0).1]
      have hy : (t.1 0).2 = -(t.2.2 0).1 := by linarith [(hsum 0).2]
      simp only [wallForm, symp_fin_one, hb, zero_mul, zero_sub, hx, hy]
      nlinarith [sq_pos_of_ne_zero hn]
