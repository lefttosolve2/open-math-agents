import OMAStatements.S_mo_442590
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_442590

theorem finSumQ_eq_442590 : ∀ (n : ℕ) (f : Fin n → ℚ), finSumQ n f = ∑ i, f i
  | 0, f => by simp [finSumQ]
  | n + 1, f => by rw [finSumQ, finSumQ_eq_442590 n, Fin.sum_univ_succ]

theorem matNMul_eq_442590 {n : ℕ} (A B : Fin n → Fin n → ℚ) :
    matNMul A B = (Matrix.of A * Matrix.of B : Matrix (Fin n) (Fin n) ℚ) := by
  funext i j
  rw [matNMul, finSumQ_eq_442590, Matrix.mul_apply]
  rfl

theorem matNBracket_eq_442590 {n : ℕ} (A B : Fin n → Fin n → ℚ) :
    Matrix.of (matNBracket A B) = (Matrix.of A * Matrix.of B - Matrix.of B * Matrix.of A :
      Matrix (Fin n) (Fin n) ℚ) := by
  funext i j
  show matNMul A B i j - matNMul B A i j = _
  rw [matNMul_eq_442590, matNMul_eq_442590]
  rfl

theorem jac_442590 {n : ℕ} (H A B : Matrix (Fin n) (Fin n) ℚ) (lam mu : ℚ)
    (hA : H * A - A * H = lam • A) (hB : H * B - B * H = mu • B) :
    H * (A * B - B * A) - (A * B - B * A) * H = (lam + mu) • (A * B - B * A) := by
  have key : H * (A * B - B * A) - (A * B - B * A) * H - (lam + mu) • (A * B - B * A) =
      (H * A - A * H - lam • A) * B - (H * B - B * H - mu • B) * A
        + A * (H * B - B * H - mu • B) - B * (H * A - A * H - lam • A) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, add_smul, smul_sub, mul_assoc]
    abel
  rw [hA, hB] at key
  simp only [sub_self, zero_mul, mul_zero, add_zero] at key
  exact sub_eq_zero.mp key

theorem p2_442590 : ∀ (n : ℕ) (H A B : Fin n → Fin n → ℚ) (lam mu : ℚ),
      (∀ i j, matNBracket H A i j = lam * A i j) →
      (∀ i j, matNBracket H B i j = mu * B i j) →
      (∀ i j, matNBracket H (matNBracket A B) i j =
        (lam + mu) * matNBracket A B i j) ∧
      (lam < 0 → mu < 0 → lam + mu < 0) ∧
      (0 < lam → 0 < mu → 0 < lam + mu) ∧
      (lam ≤ 0 → mu ≤ 0 → lam + mu ≤ 0) ∧
      (0 ≤ lam → 0 ≤ mu → 0 ≤ lam + mu) := by
  intro n H A B lam mu hA hB
  refine ⟨?_, fun a b => by linarith, fun a b => by linarith, fun a b => by linarith,
    fun a b => by linarith⟩
  have hA' : (Matrix.of H * Matrix.of A - Matrix.of A * Matrix.of H : Matrix (Fin n) (Fin n) ℚ)
      = lam • Matrix.of A := by
    rw [← matNBracket_eq_442590]; funext i j; simp [hA]
  have hB' : (Matrix.of H * Matrix.of B - Matrix.of B * Matrix.of H : Matrix (Fin n) (Fin n) ℚ)
      = mu • Matrix.of B := by
    rw [← matNBracket_eq_442590]; funext i j; simp [hB]
  have := jac_442590 _ _ _ lam mu hA' hB'
  rw [← matNBracket_eq_442590 A B] at this
  rw [← matNBracket_eq_442590] at this
  intro i j
  have := congrFun (congrFun this i) j
  exact this

theorem p1_442590 : (mat2Bracket sl2H sl2X = mat2Smul 2 sl2X ∧
     mat2Bracket sl2H sl2Y = mat2Smul (-2) sl2Y ∧
     mat2Bracket sl2X sl2Y = sl2H ∧
     (∀ a b : ℚ, mat2Bracket (mat2Smul a sl2X) (mat2Smul b sl2X) = mat2Smul 0 sl2X) ∧
     (∀ a b : ℚ, mat2Bracket (mat2Smul a sl2Y) (mat2Smul b sl2Y) = mat2Smul 0 sl2Y) ∧
     (∀ a1 a2 b1 b2 : ℚ,
       ∃ c1 c2 : ℚ,
         mat2Bracket (mat2Add (mat2Smul a1 sl2X) (mat2Smul a2 sl2H))
                     (mat2Add (mat2Smul b1 sl2X) (mat2Smul b2 sl2H)) =
         mat2Add (mat2Smul c1 sl2X) (mat2Smul c2 sl2H)) ∧
     (∀ a1 a2 b1 b2 : ℚ,
       ∃ c1 c2 : ℚ,
         mat2Bracket (mat2Add (mat2Smul a1 sl2Y) (mat2Smul a2 sl2H))
                     (mat2Add (mat2Smul b1 sl2Y) (mat2Smul b2 sl2H)) =
         mat2Add (mat2Smul c1 sl2Y) (mat2Smul c2 sl2H)) ∧
     (¬ ∃ a b : ℚ, mat2Bracket sl2X sl2Y = mat2Add (mat2Smul a sl2X) (mat2Smul b sl2Y))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2H, sl2X]; norm_num
  · simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2H, sl2Y]; norm_num
  · simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2H, sl2X, sl2Y]
  · intro a b; simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2X]
  · intro a b; simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2Y]
  · intro a1 a2 b1 b2
    refine ⟨2 * (a2 * b1 - a1 * b2), 0, ?_⟩
    simp only [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, mat2Add, sl2X, sl2H, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  · intro a1 a2 b1 b2
    refine ⟨2 * (a1 * b2 - a2 * b1), 0, ?_⟩
    simp only [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, mat2Add, sl2Y, sl2H, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, h⟩
    simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, mat2Add, sl2X, sl2Y] at h

theorem p3_442590 : ((∀ f : FPS3, ∀ a b c, vfBracket vf1 vf2 f a b c = -(dz3 f a b c)) ∧
     (∀ f : FPS3, ∀ a b c, vfBracket vf1 vf1 f a b c = 0) ∧
     (∀ f : FPS3, ∀ a b c, vfBracket vf2 vf2 f a b c = 0) ∧
     (¬ ∃ p q : FPS3, ∀ f : FPS3, ∀ a b c,
       vfBracket vf1 vf2 f a b c =
         fps3Mul p (vf1 f) a b c + fps3Mul q (vf2 f) a b c)) := by
  have br : ∀ f : FPS3, ∀ a b c, vfBracket vf1 vf2 f a b c = -(dz3 f a b c) := by
    intro f a b c
    cases b with
    | zero =>
      simp only [vfBracket, vf1, vf2, dx3, dy3, dz3, mulY3]
      push_cast; ring
    | succ b =>
      simp only [vfBracket, vf1, vf2, dx3, dy3, dz3, mulY3]
      push_cast; ring
  refine ⟨br, ?_, ?_, ?_⟩
  · intro f a b c; simp [vfBracket]
  · intro f a b c; simp [vfBracket]
  · rintro ⟨p, q, h⟩
    have := h (fun a b c => if a = 0 ∧ b = 0 ∧ c = 1 then 1 else 0) 0 0 0
    rw [br] at this
    simp [fps3Mul, finSumQ, vf1, vf2, dx3, dy3, dz3, mulY3] at this

theorem p4_442590 : (¬ ∃ phi : FPS2, dx2 phi = coordY2 ∧ dy2 phi = fun _ _ => 0) := by
  rintro ⟨phi, h1, h2⟩
  have a := congrFun (congrFun h1 0) 1
  have b := congrFun (congrFun h2 1) 0
  simp [dx2, dy2, coordY2] at a b
  rw [b] at a
  norm_num at a

end OMA.S_mo_442590

theorem OMA.solution : type_of% @OMA.S_mo_442590.main :=
  ⟨OMA.S_mo_442590.p1_442590, OMA.S_mo_442590.p2_442590, OMA.S_mo_442590.p3_442590,
    OMA.S_mo_442590.p4_442590⟩
