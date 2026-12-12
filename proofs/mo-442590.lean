import OMAStatements.S_mo_442590

namespace OMA.P_mo_442590

open OMA.S_mo_442590

private lemma part1_proof :
    mat2Bracket sl2H sl2X = mat2Smul 2 sl2X ∧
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
    (¬ ∃ a b : ℚ, mat2Bracket sl2X sl2Y = mat2Add (mat2Smul a sl2X) (mat2Smul b sl2Y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mat2Bracket mat2Sub mat2Mul mat2Smul sl2H sl2X
    apply Prod.ext <;> (apply Prod.ext <;> ring)
  · unfold mat2Bracket mat2Sub mat2Mul mat2Smul sl2H sl2Y
    apply Prod.ext <;> (apply Prod.ext <;> ring)
  · unfold mat2Bracket mat2Sub mat2Mul sl2H sl2X sl2Y
    apply Prod.ext <;> (apply Prod.ext <;> ring)
  · intro a b
    unfold mat2Bracket mat2Sub mat2Mul mat2Smul sl2X
    apply Prod.ext <;> (apply Prod.ext <;> ring)
  · intro a b
    unfold mat2Bracket mat2Sub mat2Mul mat2Smul sl2Y
    apply Prod.ext <;> (apply Prod.ext <;> ring)
  · intro a1 a2 b1 b2
    refine ⟨2 * (a2 * b1 - a1 * b2), 0, ?_⟩
    unfold mat2Bracket mat2Sub mat2Mul mat2Add mat2Smul sl2H sl2X
    apply Prod.ext <;> (apply Prod.ext <;> ring)
  · intro a1 a2 b1 b2
    refine ⟨2 * (a1 * b2 - a2 * b1), 0, ?_⟩
    unfold mat2Bracket mat2Sub mat2Mul mat2Add mat2Smul sl2H sl2Y
    apply Prod.ext <;> (apply Prod.ext <;> ring)
  · rintro ⟨a, b, h⟩
    have h11 := congrArg (fun M : Mat2 => M.1.1) h
    unfold mat2Bracket mat2Sub mat2Mul mat2Add mat2Smul sl2X sl2Y at h11
    dsimp only at h11
    have h10 : (1 : ℚ) = 0 := by
      calc (1 : ℚ) = 0 * 0 + 1 * 1 - (0 * 0 + 0 * 0) := by ring
        _ = a * 0 + b * 0 := h11
        _ = 0 := by ring
    exact absurd h10 (by decide)

private lemma finSumQ_zero : ∀ (n : ℕ) (f : Fin n → ℚ),
    (∀ i, f i = 0) → finSumQ n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      unfold finSumQ
      rw [hf 0, finSumQ_zero n (fun i => f i.succ) (fun i => hf i.succ)]
      ring

private lemma finSumQ_add : ∀ (n : ℕ) (f g : Fin n → ℚ),
    finSumQ n (fun i => f i + g i) = finSumQ n f + finSumQ n g
  | 0, _, _ => by unfold finSumQ; ring
  | n + 1, f, g => by
      unfold finSumQ
      rw [finSumQ_add n (fun i => f i.succ) (fun i => g i.succ)]
      ring

private lemma finSumQ_sub : ∀ (n : ℕ) (f g : Fin n → ℚ),
    finSumQ n (fun i => f i - g i) = finSumQ n f - finSumQ n g
  | 0, _, _ => by unfold finSumQ; ring
  | n + 1, f, g => by
      unfold finSumQ
      rw [finSumQ_sub n (fun i => f i.succ) (fun i => g i.succ)]
      ring

private lemma finSumQ_mul_left : ∀ (n : ℕ) (c : ℚ) (f : Fin n → ℚ),
    finSumQ n (fun i => c * f i) = c * finSumQ n f
  | 0, _, _ => by unfold finSumQ; ring
  | n + 1, c, f => by
      unfold finSumQ
      rw [finSumQ_mul_left n c (fun i => f i.succ)]
      ring

private lemma finSumQ_mul_right : ∀ (n : ℕ) (f : Fin n → ℚ) (c : ℚ),
    finSumQ n (fun i => f i * c) = finSumQ n f * c
  | 0, _, _ => by unfold finSumQ; ring
  | n + 1, f, c => by
      unfold finSumQ
      rw [finSumQ_mul_right n (fun i => f i.succ) c]
      ring

private lemma finSumQ_comm : ∀ (m n : ℕ) (F : Fin m → Fin n → ℚ),
    finSumQ m (fun i => finSumQ n (fun j => F i j)) =
      finSumQ n (fun j => finSumQ m (fun i => F i j))
  | 0, n, _ => by
      change 0 = finSumQ n (fun _ => 0)
      exact (finSumQ_zero n (fun _ => 0) (fun _ => rfl)).symm
  | m + 1, n, F => by
      change finSumQ n (fun j => F 0 j) + finSumQ m (fun i => finSumQ n (fun j => F i.succ j)) =
        finSumQ n (fun j => F 0 j + finSumQ m (fun i => F i.succ j))
      rw [finSumQ_comm m n (fun i j => F i.succ j), ← finSumQ_add]

private lemma matNMul_assoc {n : ℕ} (A B C : Fin n → Fin n → ℚ) (i j : Fin n) :
    matNMul (matNMul A B) C i j = matNMul A (matNMul B C) i j := by
  unfold matNMul
  have h1 : (fun l => finSumQ n (fun k => A i k * B k l) * C l j) =
      (fun l => finSumQ n (fun k => A i k * B k l * C l j)) := by
    funext l; exact (finSumQ_mul_right n _ _).symm
  have h2 : (fun k => A i k * finSumQ n (fun l => B k l * C l j)) =
      (fun k => finSumQ n (fun l => A i k * B k l * C l j)) := by
    funext k
    rw [← finSumQ_mul_left n (A i k)]
    congr 1; funext l; ring
  rw [h1, h2, finSumQ_comm]

private lemma matNMul_sub_left {n : ℕ} (A B C : Fin n → Fin n → ℚ) (i j : Fin n) :
    matNMul (fun r s => A r s - B r s) C i j = matNMul A C i j - matNMul B C i j := by
  unfold matNMul
  have h : (fun k => (A i k - B i k) * C k j) = (fun k => A i k * C k j - B i k * C k j) := by
    funext k; ring
  rw [h, finSumQ_sub]

private lemma matNMul_sub_right {n : ℕ} (A B C : Fin n → Fin n → ℚ) (i j : Fin n) :
    matNMul A (fun r s => B r s - C r s) i j = matNMul A B i j - matNMul A C i j := by
  unfold matNMul
  have h : (fun k => A i k * (B k j - C k j)) = (fun k => A i k * B k j - A i k * C k j) := by
    funext k; ring
  rw [h, finSumQ_sub]

private lemma matNMul_smul_left {n : ℕ} (c : ℚ) (A B : Fin n → Fin n → ℚ) (i j : Fin n) :
    matNMul (fun r s => c * A r s) B i j = c * matNMul A B i j := by
  unfold matNMul
  have h : (fun k => c * A i k * B k j) = (fun k => c * (A i k * B k j)) := by
    funext k; ring
  rw [h, finSumQ_mul_left]

private lemma matNMul_smul_right {n : ℕ} (c : ℚ) (A B : Fin n → Fin n → ℚ) (i j : Fin n) :
    matNMul A (fun r s => c * B r s) i j = c * matNMul A B i j := by
  unfold matNMul
  have h : (fun k => A i k * (c * B k j)) = (fun k => c * (A i k * B k j)) := by
    funext k; ring
  rw [h, finSumQ_mul_left]

private lemma part2_proof :
    ∀ (n : ℕ) (H A B : Fin n → Fin n → ℚ) (lam mu : ℚ),
      (∀ i j, matNBracket H A i j = lam * A i j) →
      (∀ i j, matNBracket H B i j = mu * B i j) →
      (∀ i j, matNBracket H (matNBracket A B) i j =
        (lam + mu) * matNBracket A B i j) ∧
      (lam < 0 → mu < 0 → lam + mu < 0) ∧
      (0 < lam → 0 < mu → 0 < lam + mu) ∧
      (lam ≤ 0 → mu ≤ 0 → lam + mu ≤ 0) ∧
      (0 ≤ lam → 0 ≤ mu → 0 ≤ lam + mu) := by
  intro n H A B lam mu hHA hHB
  refine ⟨?_, add_neg, add_pos, add_nonpos, add_nonneg⟩
  intro i j
  have hjac : matNBracket H (matNBracket A B) i j =
      matNBracket (matNBracket H A) B i j + matNBracket A (matNBracket H B) i j := by
    unfold matNBracket
    rw [matNMul_sub_right, matNMul_sub_left, matNMul_sub_left, matNMul_sub_right,
        matNMul_sub_right, matNMul_sub_left]
    rw [matNMul_assoc H A B, matNMul_assoc H B A, matNMul_assoc A B H,
        matNMul_assoc B A H, matNMul_assoc A H B, matNMul_assoc B H A]
    ring
  have hHA_eq : matNBracket H A = fun r s => lam * A r s := by
    funext r s; exact hHA r s
  have hHB_eq : matNBracket H B = fun r s => mu * B r s := by
    funext r s; exact hHB r s
  rw [hjac, hHA_eq, hHB_eq]
  unfold matNBracket
  rw [matNMul_smul_left, matNMul_smul_right, matNMul_smul_right, matNMul_smul_left]
  ring

private lemma part3_proof :
    (∀ f : FPS3, ∀ a b c, vfBracket vf1 vf2 f a b c = -(dz3 f a b c)) ∧
    (∀ f : FPS3, ∀ a b c, vfBracket vf1 vf1 f a b c = 0) ∧
    (∀ f : FPS3, ∀ a b c, vfBracket vf2 vf2 f a b c = 0) ∧
    (¬ ∃ p q : FPS3, ∀ f : FPS3, ∀ a b c,
      vfBracket vf1 vf2 f a b c =
        fps3Mul p (vf1 f) a b c + fps3Mul q (vf2 f) a b c) := by
  have hbr : ∀ f : FPS3, ∀ a b c, vfBracket vf1 vf2 f a b c = -(dz3 f a b c) := by
    intro f a b c
    unfold vfBracket vf1 vf2
    cases b with
    | zero =>
      unfold dx3 dy3 dz3 mulY3
      dsimp only
      push_cast
      ring
    | succ b' =>
      unfold dx3 dy3 dz3 mulY3
      dsimp only
      push_cast
      ring
  refine ⟨hbr, ?_, ?_, ?_⟩
  · intro f a b c; unfold vfBracket; ring
  · intro f a b c; unfold vfBracket; ring
  · rintro ⟨p, q, hpq⟩
    let coordZ3 : FPS3 := fun a b c => if a = 0 ∧ b = 0 ∧ c = 1 then 1 else 0
    have h0 := hpq coordZ3 0 0 0
    rw [hbr coordZ3 0 0 0] at h0
    have hdz : dz3 coordZ3 0 0 0 = 1 := by
      unfold dz3; simp [coordZ3]
    have hv1 : vf1 coordZ3 0 0 0 = 0 := by
      unfold vf1 dx3 mulY3; simp [coordZ3]
    have hv2 : vf2 coordZ3 0 0 0 = 0 := by
      unfold vf2 dy3; simp [coordZ3]
    have hm1 : fps3Mul p (vf1 coordZ3) 0 0 0 = 0 := by
      simp only [fps3Mul, finSumQ, Fin.val_zero, Nat.sub_zero]
      rw [hv1]; ring
    have hm2 : fps3Mul q (vf2 coordZ3) 0 0 0 = 0 := by
      simp only [fps3Mul, finSumQ, Fin.val_zero, Nat.sub_zero]
      rw [hv2]; ring
    rw [hdz, hm1, hm2] at h0
    have hneg1 : (-1 : ℚ) = 0 := by
      calc (-1 : ℚ) = -(1 : ℚ) := by ring
        _ = 0 + 0 := h0
        _ = 0 := by ring
    exact absurd hneg1 (by decide)

private lemma part4_proof :
    ¬ ∃ phi : FPS2, dx2 phi = coordY2 ∧ dy2 phi = fun _ _ => 0 := by
  rintro ⟨phi, h1, h2⟩
  have hx := congrFun (congrFun h1 0) 1
  have hy := congrFun (congrFun h2 1) 0
  unfold dx2 coordY2 at hx
  unfold dy2 at hy
  have h10 : (1 : ℚ) = 0 := by
    calc (1 : ℚ) = if (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 then (1 : ℚ) else 0 := by decide
      _ = ((0 + 1 : ℕ) : ℚ) * phi 1 1 := hx.symm
      _ = ((0 + 1 : ℕ) : ℚ) * phi 1 1 := rfl
      _ = 0 := hy
  exact absurd h10 (by decide)

end OMA.P_mo_442590

theorem OMA.solution : type_of% @OMA.S_mo_442590.main :=
  ⟨OMA.P_mo_442590.part1_proof, OMA.P_mo_442590.part2_proof,
   OMA.P_mo_442590.part3_proof, OMA.P_mo_442590.part4_proof⟩
