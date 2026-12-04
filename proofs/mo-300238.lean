import OMAStatements.S_mo_300238

private lemma zmod6_cube : ∀ x : ZMod 6, x ^ 3 = x := by
  decide

private lemma zmod6_inv_eq : ∀ x y : ZMod 6, x * y = 1 → y = x := by
  decide

private lemma zmod6_pow_mem (x : ZMod 6) (k : ℕ) :
    x ^ k = 1 ∨ x ^ k = x ∨ x ^ k = x ^ 2 := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    rcases ih with h | h | h
    · right; left; rw [pow_succ, h, one_mul]
    · right; right; rw [pow_succ, h, sq]
    · right; left; rw [pow_succ, h, ← pow_succ, zmod6_cube]

private lemma zmod6_mul_closed (x u v : ZMod 6)
    (hu : u = 1 ∨ u = x ∨ u = x ^ 2) (hv : v = 1 ∨ v = x ∨ v = x ^ 2) :
    u * v = 1 ∨ u * v = x ∨ u * v = x ^ 2 := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · left; simp
  · right; left; simp
  · right; right; simp
  · right; left; simp
  · right; right; rw [sq]
  · right; left; rw [← pow_succ', zmod6_cube]
  · right; right; simp
  · right; left; rw [← pow_succ, zmod6_cube]
  · right; right
    calc x ^ 2 * x ^ 2 = x ^ 3 * x := by ring
      _ = x * x := by rw [zmod6_cube]
      _ = x ^ 2 := by rw [sq]

private lemma zmod6_not_all :
    ∀ a b : ZMod 6, ∃ c : ZMod 6, ∀ u v : ZMod 6,
      (u = 1 ∨ u = a ∨ u = a ^ 2) → (v = 1 ∨ v = b ∨ v = b ^ 2) → c ≠ u * v := by
  decide

private lemma mat1_pow_entry {R : Type*} [Semiring R] (M : Matrix (Fin 1) (Fin 1) R) (k : ℕ) :
    (M ^ k) 0 0 = (M 0 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]

private lemma mat1_isIntPow (M V : Matrix (Fin 1) (Fin 1) (ZMod 6))
    (h : OMA.S_mo_300238.IsIntegerPower M V) :
    V 0 0 = 1 ∨ V 0 0 = M 0 0 ∨ V 0 0 = (M 0 0) ^ 2 := by
  rcases h with ⟨k, rfl⟩ | ⟨B, hMB, _, k, rfl⟩
  · rw [mat1_pow_entry]
    exact zmod6_pow_mem (M 0 0) k
  · have hmul : M 0 0 * B 0 0 = 1 := by
      have := congrArg (fun X : Matrix (Fin 1) (Fin 1) (ZMod 6) => X 0 0) hMB
      simpa [Matrix.mul_apply] using this
    have hBM : B 0 0 = M 0 0 := zmod6_inv_eq (M 0 0) (B 0 0) hmul
    rw [mat1_pow_entry, hBM]
    exact zmod6_pow_mem (M 0 0) k

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro hmain
  obtain ⟨s, t, hrep⟩ := hmain 2 3 1 Nat.prime_two Nat.prime_three zero_lt_one
  obtain ⟨c, hc⟩ := zmod6_not_all (s 0 0) (t 0 0)
  let X : Matrix (Fin 1) (Fin 1) (ZMod (2 * 3)) := Matrix.of fun _ _ => c
  obtain ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, hX⟩ := hrep X
  have hs₁' := mat1_isIntPow s s₁ hs₁
  have ht₁' := mat1_isIntPow t t₁ ht₁
  have hs₂' := mat1_isIntPow s s₂ hs₂
  have ht₂' := mat1_isIntPow t t₂ ht₂
  have hs₃' := mat1_isIntPow s s₃ hs₃
  have hu : (s₁ 0 0 * s₂ 0 0) * s₃ 0 0 = 1 ∨
      (s₁ 0 0 * s₂ 0 0) * s₃ 0 0 = s 0 0 ∨
      (s₁ 0 0 * s₂ 0 0) * s₃ 0 0 = (s 0 0) ^ 2 :=
    zmod6_mul_closed _ _ _ (zmod6_mul_closed _ _ _ hs₁' hs₂') hs₃'
  have hv : t₁ 0 0 * t₂ 0 0 = 1 ∨
      t₁ 0 0 * t₂ 0 0 = t 0 0 ∨
      t₁ 0 0 * t₂ 0 0 = (t 0 0) ^ 2 :=
    zmod6_mul_closed _ _ _ ht₁' ht₂'
  have h00 : c = ((s₁ 0 0 * s₂ 0 0) * s₃ 0 0) * (t₁ 0 0 * t₂ 0 0) := by
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 6) => M 0 0) hX
    simp only [X, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one] at h1
    rw [h1]
    ring
  exact hc _ _ hu hv h00
