import OMAStatements.S_mo_515131

namespace OMA_P_mo_515131

open OMA.S_mo_515131

section BasicHelpers

variable {M : L2Structure}

private lemma isSigma01_of_isDelta00 {φ : Formula} (h : IsDelta00 φ) : IsSigma01 φ := by
  cases φ <;> first | exact h | cases h

private lemma isPi01_of_isDelta00 {φ : Formula} (h : IsDelta00 φ) : IsPi01 φ := by
  cases φ <;> first | exact h | cases h

private lemma delta00_ind (hRCA : ModelsRCA0 M) (φ : Formula) (v : ℕ)
    (ν : ℕ → M.N) (σ : ℕ → Set M.N) (hσ : ∀ i, σ i ∈ M.S) (hφ : IsDelta00 φ)
    (h0 : evalFormula M (Function.update ν v M.zero) σ φ)
    (hstep : ∀ n : M.N, evalFormula M (Function.update ν v n) σ φ →
      evalFormula M (Function.update ν v (M.add n M.one)) σ φ) :
    ∀ n : M.N, evalFormula M (Function.update ν v n) σ φ :=
  hRCA.2.1 φ v ν σ hσ (isSigma01_of_isDelta00 hφ) h0 hstep

private lemma delta00_ca (hRCA : ModelsRCA0 M) (φ : Formula) (v : ℕ)
    (ν : ℕ → M.N) (σ : ℕ → Set M.N) (hσ : ∀ i, σ i ∈ M.S) (hφ : IsDelta00 φ) :
    {n : M.N | evalFormula M (Function.update ν v n) σ φ} ∈ M.S :=
  hRCA.2.2 φ φ v ν σ hσ (isSigma01_of_isDelta00 hφ) (isPi01_of_isDelta00 hφ) (fun _ => Iff.rfl)

private lemma add_one_ne_zero (hRCA : ModelsRCA0 M) (n : M.N) : M.add n M.one ≠ M.zero :=
  hRCA.1.1 n

private lemma add_one_inj (hRCA : ModelsRCA0 M) {m n : M.N}
    (h : M.add m M.one = M.add n M.one) : m = n :=
  hRCA.1.2.1 m n h

private lemma add_zero_m (hRCA : ModelsRCA0 M) (m : M.N) : M.add m M.zero = m :=
  hRCA.1.2.2.1 m

private lemma add_succ_m (hRCA : ModelsRCA0 M) (m n : M.N) :
    M.add m (M.add n M.one) = M.add (M.add m n) M.one :=
  hRCA.1.2.2.2.1 m n

private lemma mul_zero_m (hRCA : ModelsRCA0 M) (m : M.N) : M.mul m M.zero = M.zero :=
  hRCA.1.2.2.2.2.1 m

private lemma mul_succ_m (hRCA : ModelsRCA0 M) (m n : M.N) :
    M.mul m (M.add n M.one) = M.add (M.mul m n) m :=
  hRCA.1.2.2.2.2.2.1 m n

private lemma not_lt_zero_m (hRCA : ModelsRCA0 M) (m : M.N) : ¬ M.lt m M.zero :=
  hRCA.1.2.2.2.2.2.2.1 m

private lemma lt_succ_iff_le (hRCA : ModelsRCA0 M) (m n : M.N) :
    M.lt m (M.add n M.one) ↔ M.le m n :=
  hRCA.1.2.2.2.2.2.2.2 m n

private lemma zero_add_m (hRCA : ModelsRCA0 M) (a : M.N) : M.add M.zero a = a := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := delta00_ind hRCA (.eq (.add .zero (.var 0)) (.var 0)) 0
    (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) trivial
    (by simp [evalFormula, evalTerm, add_zero_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self] at ih ⊢
      rw [add_succ_m hRCA, ih])
    a
  simpa [evalFormula, evalTerm] using h

private lemma add_assoc_m (hRCA : ModelsRCA0 M) (a b c : M.N) :
    M.add (M.add a b) c = M.add a (M.add b c) := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  let ν : ℕ → M.N := fun i => if i = 1 then a else b
  have h := delta00_ind hRCA
    (.eq (.add (.add (.var 1) (.var 2)) (.var 0)) (.add (.var 1) (.add (.var 2) (.var 0))))
    0 ν (fun _ => A0) (fun _ => hA0) trivial
    (by simp [evalFormula, evalTerm, ν, add_zero_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 0), ν] at ih ⊢
      rw [add_succ_m hRCA, add_succ_m hRCA, add_succ_m hRCA, ih])
    c
  simpa [evalFormula, evalTerm, ν] using h

private lemma succ_add_m (hRCA : ModelsRCA0 M) (a b : M.N) :
    M.add (M.add a M.one) b = M.add (M.add a b) M.one := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  let ν : ℕ → M.N := fun _ => a
  have h := delta00_ind hRCA
    (.eq (.add (.add (.var 1) .one) (.var 0)) (.add (.add (.var 1) (.var 0)) .one))
    0 ν (fun _ => A0) (fun _ => hA0) trivial
    (by simp [evalFormula, evalTerm, ν, add_zero_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), ν] at ih ⊢
      rw [add_succ_m hRCA, add_succ_m hRCA, ih])
    b
  simpa [evalFormula, evalTerm, ν] using h

private lemma add_comm_m (hRCA : ModelsRCA0 M) (a b : M.N) : M.add a b = M.add b a := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  let ν : ℕ → M.N := fun _ => a
  have h := delta00_ind hRCA
    (.eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1)))
    0 ν (fun _ => A0) (fun _ => hA0) trivial
    (by simp [evalFormula, evalTerm, ν, add_zero_m hRCA, zero_add_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), ν] at ih ⊢
      rw [add_succ_m hRCA, succ_add_m hRCA, ih])
    b
  simpa [evalFormula, evalTerm, ν] using h

private lemma add_right_cancel_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (heq : M.add a c = M.add b c) : a = b := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  let ν : ℕ → M.N := fun i => if i = 1 then a else b
  have h := delta00_ind hRCA
    (.imp (.eq (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0))) (.eq (.var 1) (.var 2)))
    0 ν (fun _ => A0) (fun _ => hA0) ⟨trivial, trivial⟩
    (by
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 0), ν]
      intro h0
      rwa [add_zero_m hRCA, add_zero_m hRCA] at h0)
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 0), ν] at ih ⊢
      intro hs
      rw [add_succ_m hRCA, add_succ_m hRCA] at hs
      exact ih (add_one_inj hRCA hs))
    c
  simp only [evalFormula, evalTerm, Function.update_self,
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 0),
    Function.update_of_ne (by decide : (2 : ℕ) ≠ 0), ν] at h
  exact h heq

private lemma add_left_cancel_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (heq : M.add c a = M.add c b) : a = b := by
  rw [add_comm_m hRCA c a, add_comm_m hRCA c b] at heq
  exact add_right_cancel_m hRCA heq

private lemma zero_mul_m (hRCA : ModelsRCA0 M) (a : M.N) : M.mul M.zero a = M.zero := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := delta00_ind hRCA (.eq (.mul .zero (.var 0)) .zero) 0
    (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) trivial
    (by simp [evalFormula, evalTerm, mul_zero_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self] at ih ⊢
      rw [mul_succ_m hRCA, ih, add_zero_m hRCA])
    a
  simpa [evalFormula, evalTerm] using h

private lemma mul_one_m (hRCA : ModelsRCA0 M) (a : M.N) : M.mul a M.one = a := by
  have h1 : M.one = M.add M.zero M.one := (zero_add_m hRCA M.one).symm
  rw [h1, mul_succ_m hRCA, mul_zero_m hRCA, zero_add_m hRCA]

private lemma one_mul_m (hRCA : ModelsRCA0 M) (a : M.N) : M.mul M.one a = a := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := delta00_ind hRCA (.eq (.mul .one (.var 0)) (.var 0)) 0
    (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) trivial
    (by simp [evalFormula, evalTerm, mul_zero_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self] at ih ⊢
      rw [mul_succ_m hRCA, ih])
    a
  simpa [evalFormula, evalTerm] using h

private lemma mul_add_m (hRCA : ModelsRCA0 M) (a b c : M.N) :
    M.mul a (M.add b c) = M.add (M.mul a b) (M.mul a c) := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  let ν : ℕ → M.N := fun i => if i = 1 then a else b
  have h := delta00_ind hRCA
    (.eq (.mul (.var 1) (.add (.var 2) (.var 0)))
      (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 0))))
    0 ν (fun _ => A0) (fun _ => hA0) trivial
    (by simp [evalFormula, evalTerm, ν, add_zero_m hRCA, mul_zero_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 0), ν] at ih ⊢
      rw [add_succ_m hRCA, mul_succ_m hRCA, ih, mul_succ_m hRCA, add_assoc_m hRCA])
    c
  simpa [evalFormula, evalTerm, ν] using h

private lemma succ_mul_m (hRCA : ModelsRCA0 M) (a b : M.N) :
    M.mul (M.add a M.one) b = M.add (M.mul a b) b := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  let ν : ℕ → M.N := fun _ => a
  have h := delta00_ind hRCA
    (.eq (.mul (.add (.var 1) .one) (.var 0)) (.add (.mul (.var 1) (.var 0)) (.var 0)))
    0 ν (fun _ => A0) (fun _ => hA0) trivial
    (by simp [evalFormula, evalTerm, ν, mul_zero_m hRCA, add_zero_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), ν] at ih ⊢
      rw [mul_succ_m hRCA, ih, mul_succ_m hRCA,
        add_assoc_m hRCA, add_assoc_m hRCA, add_succ_m hRCA,
        add_comm_m hRCA n a, add_succ_m hRCA, add_assoc_m hRCA, ← add_succ_m hRCA])
    b
  simpa [evalFormula, evalTerm, ν] using h

private lemma mul_comm_m (hRCA : ModelsRCA0 M) (a b : M.N) : M.mul a b = M.mul b a := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  let ν : ℕ → M.N := fun _ => a
  have h := delta00_ind hRCA
    (.eq (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1)))
    0 ν (fun _ => A0) (fun _ => hA0) trivial
    (by simp [evalFormula, evalTerm, ν, mul_zero_m hRCA, zero_mul_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), ν] at ih ⊢
      rw [mul_succ_m hRCA, succ_mul_m hRCA, ih])
    b
  simpa [evalFormula, evalTerm, ν] using h

private lemma add_mul_m (hRCA : ModelsRCA0 M) (a b c : M.N) :
    M.mul (M.add a b) c = M.add (M.mul a c) (M.mul b c) := by
  rw [mul_comm_m hRCA, mul_add_m hRCA, mul_comm_m hRCA c a, mul_comm_m hRCA c b]

private lemma mul_assoc_m (hRCA : ModelsRCA0 M) (a b c : M.N) :
    M.mul (M.mul a b) c = M.mul a (M.mul b c) := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  let ν : ℕ → M.N := fun i => if i = 1 then a else b
  have h := delta00_ind hRCA
    (.eq (.mul (.mul (.var 1) (.var 2)) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.var 0))))
    0 ν (fun _ => A0) (fun _ => hA0) trivial
    (by simp [evalFormula, evalTerm, ν, mul_zero_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 0), ν] at ih ⊢
      rw [mul_succ_m hRCA, mul_succ_m hRCA, mul_add_m hRCA, ih])
    c
  simpa [evalFormula, evalTerm, ν] using h

/-- Commutative semiring structure on `M.N` derived from `ModelsRCA0 M`, allowing `ring` on `M.N`. -/
private abbrev commSemiringOfRCA0 (hRCA : ModelsRCA0 M) : CommSemiring M.N where
  add := M.add
  zero := M.zero
  mul := M.mul
  one := M.one
  add_assoc := add_assoc_m hRCA
  zero_add := zero_add_m hRCA
  add_zero := add_zero_m hRCA
  add_comm := add_comm_m hRCA
  nsmul := fun k x => Nat.rec M.zero (fun _ acc => M.add acc x) k
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  left_distrib := mul_add_m hRCA
  right_distrib := add_mul_m hRCA
  zero_mul := zero_mul_m hRCA
  mul_zero := mul_zero_m hRCA
  mul_assoc := mul_assoc_m hRCA
  one_mul := one_mul_m hRCA
  mul_one := mul_one_m hRCA
  mul_comm := mul_comm_m hRCA
  npow := fun k x => Nat.rec M.one (fun _ acc => M.mul acc x) k
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl

private lemma le_refl_m (a : M.N) : M.le a a := Or.inr rfl

private lemma lt_succ_self_m (hRCA : ModelsRCA0 M) (a : M.N) : M.lt a (M.add a M.one) :=
  (lt_succ_iff_le hRCA a a).mpr (Or.inr rfl)

private lemma lt_succ_of_lt_m (hRCA : ModelsRCA0 M) {a b : M.N} (h : M.lt a b) :
    M.lt a (M.add b M.one) :=
  (lt_succ_iff_le hRCA a b).mpr (Or.inl h)

private lemma lt_succ_of_le_m (hRCA : ModelsRCA0 M) {a b : M.N} (h : M.le a b) :
    M.lt a (M.add b M.one) :=
  (lt_succ_iff_le hRCA a b).mpr h

private lemma lt_trans_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (hab : M.lt a b) (hbc : M.lt b c) : M.lt a c := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := delta00_ind hRCA
    (.ballN 1 (.var 0) (.ballN 2 (.var 1) (.lt (.var 2) (.var 0))))
    0 (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) trivial
    (by
      intro b' hb'
      exact False.elim (not_lt_zero_m hRCA b' hb'))
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self] at ih ⊢
      intro b' hb' a' ha'
      simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
      rcases (lt_succ_iff_le hRCA b' n).mp hb' with hlt | heq
      · have ih' := ih b' hlt a' (by simpa [Function.update] using ha')
        simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self] at ih'
        exact lt_succ_of_lt_m hRCA ih'
      · subst heq
        exact lt_succ_of_lt_m hRCA ha')
    c
  simp only [evalFormula, evalTerm, Function.update_self] at h
  have h' := h b hbc a (by simpa [Function.update] using hab)
  simpa [Function.update] using h'

private lemma ne_succ_self_m (hRCA : ModelsRCA0 M) (a : M.N) : a ≠ M.add a M.one := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := delta00_ind hRCA
    (.not (.eq (.var 0) (.add (.var 0) .one)))
    0 (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) trivial
    (by
      simp only [evalFormula, evalTerm, Function.update_self]
      intro h0
      exact add_one_ne_zero hRCA M.zero h0.symm)
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self] at ih ⊢
      intro h1
      exact ih (add_one_inj hRCA h1))
    a
  simpa [evalFormula, evalTerm] using h

private lemma lt_irrefl_m (hRCA : ModelsRCA0 M) (a : M.N) : ¬ M.lt a a := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := delta00_ind hRCA
    (.not (.lt (.var 0) (.var 0)))
    0 (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) trivial
    (by
      simp only [evalFormula, evalTerm, Function.update_self]
      exact not_lt_zero_m hRCA M.zero)
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self] at ih ⊢
      intro hlt
      rcases (lt_succ_iff_le hRCA (M.add n M.one) n).mp hlt with h1 | h2
      · exact ih (lt_trans_m hRCA (lt_succ_self_m hRCA n) h1)
      · exact ne_succ_self_m hRCA n h2.symm)
    a
  simpa [evalFormula, evalTerm] using h

private lemma lt_asymm_m (hRCA : ModelsRCA0 M) {a b : M.N} (h1 : M.lt a b) (h2 : M.lt b a) :
    False :=
  lt_irrefl_m hRCA a (lt_trans_m hRCA h1 h2)

private lemma lt_of_le_of_lt_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (hab : M.le a b) (hbc : M.lt b c) : M.lt a c := by
  rcases hab with hlt | rfl
  · exact lt_trans_m hRCA hlt hbc
  · exact hbc

private lemma lt_of_lt_of_le_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (hab : M.lt a b) (hbc : M.le b c) : M.lt a c := by
  rcases hbc with hlt | rfl
  · exact lt_trans_m hRCA hab hlt
  · exact hab

private lemma le_trans_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (hab : M.le a b) (hbc : M.le b c) : M.le a c := by
  rcases hab with h1 | rfl
  · exact Or.inl (lt_of_lt_of_le_m hRCA h1 hbc)
  · exact hbc

private lemma le_antisymm_m (hRCA : ModelsRCA0 M) {a b : M.N}
    (h1 : M.le a b) (h2 : M.le b a) : a = b := by
  rcases h1 with hlt1 | rfl
  · rcases h2 with hlt2 | rfl
    · exact False.elim (lt_asymm_m hRCA hlt1 hlt2)
    · rfl
  · rfl

private lemma not_lt_of_le_m (hRCA : ModelsRCA0 M) {a b : M.N} (h : M.le a b) : ¬ M.lt b a :=
  fun hlt => lt_irrefl_m hRCA a (lt_of_le_of_lt_m hRCA h hlt)

private lemma not_le_of_lt_m (hRCA : ModelsRCA0 M) {a b : M.N} (h : M.lt a b) : ¬ M.le b a :=
  fun hle => not_lt_of_le_m hRCA hle h

private lemma zero_le_m (hRCA : ModelsRCA0 M) (a : M.N) : M.le M.zero a := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := delta00_ind hRCA
    (.or (.lt .zero (.var 0)) (.eq .zero (.var 0)))
    0 (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) ⟨trivial, trivial⟩
    (by simp [evalFormula, evalTerm])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self] at ih ⊢
      exact Or.inl (lt_succ_of_le_m hRCA ih))
    a
  simpa [evalFormula, evalTerm, L2Structure.le] using h

private lemma succ_le_of_lt_m (hRCA : ModelsRCA0 M) {a b : M.N} (hab : M.lt a b) :
    M.le (M.add a M.one) b := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := delta00_ind hRCA
    (.ballN 1 (.var 0) (.or (.lt (.add (.var 1) .one) (.var 0)) (.eq (.add (.var 1) .one) (.var 0))))
    0 (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) ⟨trivial, trivial⟩
    (by
      intro a' ha'
      exact False.elim (not_lt_zero_m hRCA a' ha'))
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self] at ih ⊢
      intro a' ha'
      simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
      rcases (lt_succ_iff_le hRCA a' n).mp ha' with hlt | heq
      · have ih' := ih a' hlt
        simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self] at ih'
        exact Or.inl (lt_succ_of_le_m hRCA ih')
      · subst heq; exact Or.inr rfl)
    b
  simp only [evalFormula, evalTerm, Function.update_self] at h
  have h' := h a hab
  simpa [Function.update, L2Structure.le] using h'

private lemma lt_trichotomy_m (hRCA : ModelsRCA0 M) (a b : M.N) :
    M.lt a b ∨ a = b ∨ M.lt b a := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  let ν : ℕ → M.N := fun _ => a
  have h := delta00_ind hRCA
    (.or (.lt (.var 1) (.var 0)) (.or (.eq (.var 1) (.var 0)) (.lt (.var 0) (.var 1))))
    0 ν (fun _ => A0) (fun _ => hA0) ⟨trivial, trivial, trivial⟩
    (by
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), ν]
      rcases zero_le_m hRCA a with hpos | hzero
      · exact Or.inr (Or.inr hpos)
      · exact Or.inr (Or.inl hzero.symm))
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), ν] at ih ⊢
      rcases ih with hlt | heq | hgt
      · exact Or.inl (lt_succ_of_lt_m hRCA hlt)
      · rw [heq]; exact Or.inl (lt_succ_self_m hRCA n)
      · rcases succ_le_of_lt_m hRCA hgt with hlt' | heq'
        · exact Or.inr (Or.inr hlt')
        · exact Or.inr (Or.inl heq'.symm))
    b
  simpa [evalFormula, evalTerm, ν] using h

private lemma le_total_m (hRCA : ModelsRCA0 M) (a b : M.N) : M.le a b ∨ M.le b a := by
  rcases lt_trichotomy_m hRCA a b with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)

private lemma le_of_not_lt_m (hRCA : ModelsRCA0 M) {a b : M.N} (h : ¬ M.lt a b) : M.le b a := by
  rcases lt_trichotomy_m hRCA a b with h1 | h2 | h3
  · exact False.elim (h h1)
  · exact Or.inr h2.symm
  · exact Or.inl h3

private lemma exists_add_succ_of_lt (hRCA : ModelsRCA0 M) {a b : M.N} (hab : M.lt a b) :
    ∃ k : M.N, M.add a (M.add k M.one) = b := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := delta00_ind hRCA
    (.ballN 1 (.var 0) (.bexN 2 (.var 0) (.eq (.add (.var 1) (.add (.var 2) .one)) (.var 0))))
    0 (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) trivial
    (by
      intro a' ha'
      exact False.elim (not_lt_zero_m hRCA a' ha'))
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self] at ih ⊢
      intro a' ha'
      simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
      rcases (lt_succ_iff_le hRCA a' n).mp ha' with hlt | heq
      · rcases ih a' hlt with ⟨k, hklt, hkeq⟩
        simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
          Function.update_self] at hklt hkeq
        refine ⟨M.add k M.one, ?_, ?_⟩
        · exact lt_succ_of_le_m hRCA (succ_le_of_lt_m hRCA hklt)
        · simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
            Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self]
          rw [add_succ_m hRCA, hkeq]
      · subst heq
        refine ⟨M.zero, ?_, ?_⟩
        · exact lt_succ_of_le_m hRCA (zero_le_m hRCA a')
        · simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
            Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self]
          rw [zero_add_m hRCA])
    b
  simp only [evalFormula, evalTerm, Function.update_self] at h
  rcases h a hab with ⟨k, _, hkeq⟩
  simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self] at hkeq
  exact ⟨k, hkeq⟩

private lemma exists_add_of_le (hRCA : ModelsRCA0 M) {a b : M.N} (hab : M.le a b) :
    ∃ k : M.N, M.add a k = b := by
  rcases hab with hlt | rfl
  · rcases exists_add_succ_of_lt hRCA hlt with ⟨k, hk⟩
    exact ⟨M.add k M.one, hk⟩
  · exact ⟨M.zero, add_zero_m hRCA a⟩

private lemma lt_add_succ_m (hRCA : ModelsRCA0 M) (a k : M.N) :
    M.lt a (M.add a (M.add k M.one)) := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  let ν : ℕ → M.N := fun _ => a
  have h := delta00_ind hRCA
    (.lt (.var 1) (.add (.var 1) (.add (.var 0) .one)))
    0 ν (fun _ => A0) (fun _ => hA0) trivial
    (by
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), ν]
      rw [zero_add_m hRCA]
      exact lt_succ_self_m hRCA a)
    (by
      intro n ih
      simp only [evalFormula, evalTerm, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), ν] at ih ⊢
      rw [add_succ_m hRCA]
      exact lt_succ_of_lt_m hRCA ih)
    k
  simpa [evalFormula, evalTerm, ν] using h

private lemma le_add_right_m (hRCA : ModelsRCA0 M) (a k : M.N) : M.le a (M.add a k) := by
  rcases zero_le_m hRCA k with hpos | hzero
  · rcases exists_add_succ_of_lt hRCA hpos with ⟨j, hj⟩
    rw [zero_add_m hRCA] at hj
    rw [← hj]
    exact Or.inl (lt_add_succ_m hRCA a j)
  · rw [← hzero, add_zero_m hRCA]
    exact Or.inr rfl

private lemma le_add_left_m (hRCA : ModelsRCA0 M) (a k : M.N) : M.le k (M.add a k) := by
  rw [add_comm_m hRCA]; exact le_add_right_m hRCA k a

private lemma zero_lt_succ_m (hRCA : ModelsRCA0 M) (a : M.N) : M.lt M.zero (M.add a M.one) :=
  lt_succ_of_le_m hRCA (zero_le_m hRCA a)

private lemma zero_lt_two_m (hRCA : ModelsRCA0 M) : M.lt M.zero (M.add M.one M.one) :=
  zero_lt_succ_m hRCA M.one

private lemma add_lt_add_right_m (hRCA : ModelsRCA0 M) {a b : M.N} (h : M.lt a b) (c : M.N) :
    M.lt (M.add a c) (M.add b c) := by
  rcases exists_add_succ_of_lt hRCA h with ⟨k, rfl⟩
  have heq : M.add (M.add a (M.add k M.one)) c = M.add (M.add a c) (M.add k M.one) := by
    let := commSemiringOfRCA0 hRCA
    change (a + (k + 1)) + c = (a + c) + (k + 1)
    ring
  rw [heq]
  exact lt_add_succ_m hRCA (M.add a c) k

private lemma add_lt_add_left_m (hRCA : ModelsRCA0 M) {a b : M.N} (h : M.lt a b) (c : M.N) :
    M.lt (M.add c a) (M.add c b) := by
  rw [add_comm_m hRCA c a, add_comm_m hRCA c b]
  exact add_lt_add_right_m hRCA h c

private lemma add_le_add_right_m (hRCA : ModelsRCA0 M) {a b : M.N} (h : M.le a b) (c : M.N) :
    M.le (M.add a c) (M.add b c) := by
  rcases h with hlt | rfl
  · exact Or.inl (add_lt_add_right_m hRCA hlt c)
  · exact Or.inr rfl

private lemma add_le_add_left_m (hRCA : ModelsRCA0 M) {a b : M.N} (h : M.le a b) (c : M.N) :
    M.le (M.add c a) (M.add c b) := by
  rw [add_comm_m hRCA c a, add_comm_m hRCA c b]
  exact add_le_add_right_m hRCA h c

private lemma add_le_add_m (hRCA : ModelsRCA0 M) {a b c d : M.N}
    (h1 : M.le a b) (h2 : M.le c d) : M.le (M.add a c) (M.add b d) :=
  le_trans_m hRCA (add_le_add_right_m hRCA h1 c) (add_le_add_left_m hRCA h2 b)

private lemma add_lt_add_of_lt_of_le_m (hRCA : ModelsRCA0 M) {a b c d : M.N}
    (h1 : M.lt a b) (h2 : M.le c d) : M.lt (M.add a c) (M.add b d) :=
  lt_of_lt_of_le_m hRCA (add_lt_add_right_m hRCA h1 c) (add_le_add_left_m hRCA h2 b)

private lemma add_lt_add_of_le_of_lt_m (hRCA : ModelsRCA0 M) {a b c d : M.N}
    (h1 : M.le a b) (h2 : M.lt c d) : M.lt (M.add a c) (M.add b d) :=
  lt_of_le_of_lt_m hRCA (add_le_add_right_m hRCA h1 c) (add_lt_add_left_m hRCA h2 b)

private lemma lt_of_add_lt_add_right_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (h : M.lt (M.add a c) (M.add b c)) : M.lt a b := by
  rcases lt_trichotomy_m hRCA a b with h1 | rfl | h3
  · exact h1
  · exact False.elim (lt_irrefl_m hRCA _ h)
  · exact False.elim (lt_asymm_m hRCA h (add_lt_add_right_m hRCA h3 c))

private lemma le_of_add_le_add_right_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (h : M.le (M.add a c) (M.add b c)) : M.le a b := by
  rcases lt_trichotomy_m hRCA a b with h1 | rfl | h3
  · exact Or.inl h1
  · exact Or.inr rfl
  · exact False.elim (not_lt_of_le_m hRCA h (add_lt_add_right_m hRCA h3 c))

private lemma mul_pos_m (hRCA : ModelsRCA0 M) {a b : M.N}
    (ha : M.lt M.zero a) (hb : M.lt M.zero b) : M.lt M.zero (M.mul a b) := by
  rcases exists_add_succ_of_lt hRCA ha with ⟨a', ha'⟩
  rcases exists_add_succ_of_lt hRCA hb with ⟨b', hb'⟩
  rw [zero_add_m hRCA] at ha' hb'
  rw [← ha', ← hb']
  have heq : M.mul (M.add a' M.one) (M.add b' M.one) =
      M.add (M.add (M.mul a' b') (M.add a' b')) M.one := by
    let := commSemiringOfRCA0 hRCA
    change (a' + 1) * (b' + 1) = (a' * b' + (a' + b')) + 1
    ring
  rw [heq]
  exact zero_lt_succ_m hRCA _

private lemma mul_lt_mul_of_pos_right_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (hab : M.lt a b) (hc : M.lt M.zero c) : M.lt (M.mul a c) (M.mul b c) := by
  rcases exists_add_succ_of_lt hRCA hab with ⟨k, rfl⟩
  rw [add_mul_m hRCA]
  have hpos : M.lt M.zero (M.mul (M.add k M.one) c) :=
    mul_pos_m hRCA (zero_lt_succ_m hRCA k) hc
  have h2 := add_lt_add_left_m hRCA hpos (M.mul a c)
  rwa [add_zero_m hRCA] at h2

private lemma mul_le_mul_of_nonneg_right_m (hRCA : ModelsRCA0 M) {a b : M.N}
    (hab : M.le a b) (c : M.N) : M.le (M.mul a c) (M.mul b c) := by
  rcases exists_add_of_le hRCA hab with ⟨k, rfl⟩
  rw [add_mul_m hRCA]
  exact le_add_right_m hRCA _ _

private lemma mul_le_mul_of_nonneg_left_m (hRCA : ModelsRCA0 M) {a b : M.N}
    (hab : M.le a b) (c : M.N) : M.le (M.mul c a) (M.mul c b) := by
  rw [mul_comm_m hRCA c a, mul_comm_m hRCA c b]
  exact mul_le_mul_of_nonneg_right_m hRCA hab c

private lemma lt_of_mul_lt_mul_right_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (h : M.lt (M.mul a c) (M.mul b c)) : M.lt a b := by
  rcases lt_trichotomy_m hRCA a b with h1 | rfl | h3
  · exact h1
  · exact False.elim (lt_irrefl_m hRCA _ h)
  · exact False.elim (not_lt_of_le_m hRCA (mul_le_mul_of_nonneg_right_m hRCA (Or.inl h3) c) h)

private lemma le_of_mul_le_mul_right_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (h : M.le (M.mul a c) (M.mul b c)) (hc : M.lt M.zero c) : M.le a b := by
  rcases lt_trichotomy_m hRCA a b with h1 | rfl | h3
  · exact Or.inl h1
  · exact Or.inr rfl
  · exact False.elim (not_lt_of_le_m hRCA h (mul_lt_mul_of_pos_right_m hRCA h3 hc))

private lemma mul_right_cancel_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (h : M.mul a c = M.mul b c) (hc : M.lt M.zero c) : a = b :=
  le_antisymm_m hRCA
    (le_of_mul_le_mul_right_m hRCA (Or.inr h) hc)
    (le_of_mul_le_mul_right_m hRCA (Or.inr h.symm) hc)

private lemma mul_left_cancel_m (hRCA : ModelsRCA0 M) {a b c : M.N}
    (h : M.mul c a = M.mul c b) (hc : M.lt M.zero c) : a = b := by
  rw [mul_comm_m hRCA c a, mul_comm_m hRCA c b] at h
  exact mul_right_cancel_m hRCA h hc

end BasicHelpers

section Pairing

variable {M : L2Structure}

private def tTwo : Term := .add .one .one

private def tPairBound (a b : Term) : Term :=
  .mul (.add (.add a b) .one) (.add (.add a b) .one)

private def fLe (a b : Term) : Formula := .or (.lt a b) (.eq a b)

private def fPair (a b p : Term) : Formula :=
  .eq (.mul tTwo p) (.add (.mul (.add a b) (.add (.add a b) .one)) (.mul tTwo a))

private lemma exists_half_mul_succ (hRCA : ModelsRCA0 M) (s : M.N) :
    ∃ h : M.N, M.mul (M.add M.one M.one) h = M.mul s (M.add s M.one) := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := hRCA.2.1
    (.exN 1 (.eq (.mul tTwo (.var 1)) (.mul (.var 0) (.add (.var 0) .one))))
    0 (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) trivial
    (by
      refine ⟨M.zero, ?_⟩
      simp [evalFormula, evalTerm, tTwo, mul_zero_m hRCA, zero_mul_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, tTwo, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at ih ⊢
      rcases ih with ⟨k, hk⟩
      refine ⟨M.add (M.add k n) M.one, ?_⟩
      let := commSemiringOfRCA0 hRCA
      change (1 + 1) * ((k + n) + 1) = (n + 1) * ((n + 1) + 1)
      have hk' : (1 + 1) * k = n * (n + 1) := hk
      calc
        (1 + 1) * ((k + n) + 1) = (1 + 1) * k + (1 + 1) * (n + 1) := by ring
        _ = n * (n + 1) + (1 + 1) * (n + 1) := by rw [hk']
        _ = (n + 1) * ((n + 1) + 1) := by ring)
    s
  simpa [evalFormula, evalTerm, tTwo] using h

private lemma exists_pair (hRCA : ModelsRCA0 M) (a b : M.N) : ∃ p : M.N, IsPair M a b p := by
  rcases exists_half_mul_succ hRCA (M.add a b) with ⟨h, hh⟩
  refine ⟨M.add h a, ?_⟩
  unfold IsPair
  dsimp only
  rw [mul_add_m hRCA, hh]

private lemma isPair_unique (hRCA : ModelsRCA0 M) {a b p₁ p₂ : M.N}
    (h1 : IsPair M a b p₁) (h2 : IsPair M a b p₂) : p₁ = p₂ :=
  mul_left_cancel_m hRCA (h1.trans h2.symm) (zero_lt_two_m hRCA)

private lemma isPair_le (hRCA : ModelsRCA0 M) {a b p : M.N} (h : IsPair M a b p) :
    M.le a p ∧ M.le b p := by
  have h2pos := zero_lt_two_m hRCA
  constructor
  · apply le_of_mul_le_mul_right_m hRCA _ h2pos
    rw [mul_comm_m hRCA a, mul_comm_m hRCA p, h]
    exact le_add_left_m hRCA _ _
  · rcases zero_le_m hRCA b with hbpos | hbz
    · rcases exists_add_succ_of_lt hRCA hbpos with ⟨b', hb'⟩
      rw [zero_add_m hRCA] at hb'
      apply le_of_mul_le_mul_right_m hRCA _ h2pos
      rw [mul_comm_m hRCA b, mul_comm_m hRCA p, h]
      have hge2 : M.le (M.add M.one M.one) (M.add (M.add a b) M.one) := by
        rw [← hb']
        have heq : M.add (M.add a (M.add b' M.one)) M.one =
            M.add (M.add M.one M.one) (M.add a b') := by
          let := commSemiringOfRCA0 hRCA
          change (a + (b' + 1)) + 1 = (1 + 1) + (a + b')
          ring
        rw [heq]
        exact le_add_right_m hRCA _ _
      have hstep1 : M.le (M.mul (M.add M.one M.one) b) (M.mul (M.add a b) (M.add M.one M.one)) := by
        rw [mul_comm_m hRCA (M.add M.one M.one) b]
        exact mul_le_mul_of_nonneg_right_m hRCA (le_add_left_m hRCA a b) _
      have hstep2 : M.le (M.mul (M.add a b) (M.add M.one M.one))
          (M.mul (M.add a b) (M.add (M.add a b) M.one)) :=
        mul_le_mul_of_nonneg_left_m hRCA hge2 (M.add a b)
      exact le_trans_m hRCA (le_trans_m hRCA hstep1 hstep2) (le_add_right_m hRCA _ _)
    · rw [← hbz]; exact zero_le_m hRCA p

private lemma isPair_lt_bound (hRCA : ModelsRCA0 M) {a b p : M.N} (h : IsPair M a b p) :
    M.lt p (M.mul (M.add (M.add a b) M.one) (M.add (M.add a b) M.one)) := by
  have h2pos := zero_lt_two_m hRCA
  have hlt : M.lt (M.mul p (M.add M.one M.one))
      (M.mul (M.mul (M.add (M.add a b) M.one) (M.add (M.add a b) M.one)) (M.add M.one M.one)) := by
    rw [mul_comm_m hRCA p, h]
    have hdiff : M.mul (M.mul (M.add (M.add a b) M.one) (M.add (M.add a b) M.one))
          (M.add M.one M.one) =
        M.add (M.add (M.mul (M.add a b) (M.add (M.add a b) M.one))
          (M.mul (M.add M.one M.one) a))
          (M.add (M.add (M.mul (M.add a b) (M.add a b))
            (M.add (M.add a b) (M.mul (M.add M.one M.one) b)))
            (M.add M.one M.one)) := by
      let := commSemiringOfRCA0 hRCA
      change ((a + b + 1) * (a + b + 1)) * (1 + 1) =
        ((a + b) * (a + b + 1) + (1 + 1) * a) +
        (((a + b) * (a + b) + ((a + b) + (1 + 1) * b)) + (1 + 1))
      ring
    rw [hdiff]
    have hpos : M.lt M.zero (M.add (M.add (M.mul (M.add a b) (M.add a b))
        (M.add (M.add a b) (M.mul (M.add M.one M.one) b))) (M.add M.one M.one)) := by
      rw [← add_assoc_m hRCA]
      exact zero_lt_succ_m hRCA _
    have h2 := add_lt_add_left_m hRCA hpos
      (M.add (M.mul (M.add a b) (M.add (M.add a b) M.one)) (M.mul (M.add M.one M.one) a))
    rwa [add_zero_m hRCA] at h2
  exact lt_of_mul_lt_mul_right_m hRCA hlt

private lemma isPair_inj (hRCA : ModelsRCA0 M) {a₁ b₁ a₂ b₂ p : M.N}
    (h1 : IsPair M a₁ b₁ p) (h2 : IsPair M a₂ b₂ p) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hs_ne : ∀ {x₁ y₁ x₂ y₂ : M.N}, IsPair M x₁ y₁ p → IsPair M x₂ y₂ p →
      ¬ M.lt (M.add x₁ y₁) (M.add x₂ y₂) := by
    intro x₁ y₁ x₂ y₂ hp1 hp2 hlt
    have hsle : M.le (M.add (M.add x₁ y₁) M.one) (M.add x₂ y₂) := succ_le_of_lt_m hRCA hlt
    let s₁ := M.add x₁ y₁
    let s₂ := M.add x₂ y₂
    have hupper : M.lt (M.mul (M.add M.one M.one) p)
        (M.mul (M.add s₁ M.one) (M.add (M.add s₁ M.one) M.one)) := by
      rw [hp1]
      have hle_a : M.le (M.mul (M.add M.one M.one) x₁) (M.mul (M.add M.one M.one) s₁) :=
        mul_le_mul_of_nonneg_left_m hRCA (le_add_right_m hRCA x₁ y₁) _
      have h1' : M.le (M.add (M.mul s₁ (M.add s₁ M.one)) (M.mul (M.add M.one M.one) x₁))
          (M.add (M.mul s₁ (M.add s₁ M.one)) (M.mul (M.add M.one M.one) s₁)) :=
        add_le_add_left_m hRCA hle_a _
      have heq : M.mul (M.add s₁ M.one) (M.add (M.add s₁ M.one) M.one) =
          M.add (M.add (M.mul s₁ (M.add s₁ M.one)) (M.mul (M.add M.one M.one) s₁))
            (M.add M.one M.one) := by
        let := commSemiringOfRCA0 hRCA
        change (s₁ + 1) * ((s₁ + 1) + 1) = (s₁ * (s₁ + 1) + (1 + 1) * s₁) + (1 + 1)
        ring
      rw [heq]
      have hlt' : M.lt (M.add (M.mul s₁ (M.add s₁ M.one)) (M.mul (M.add M.one M.one) s₁))
          (M.add (M.add (M.mul s₁ (M.add s₁ M.one)) (M.mul (M.add M.one M.one) s₁))
            (M.add M.one M.one)) := by
        have hpos := add_lt_add_left_m hRCA (zero_lt_two_m hRCA)
          (M.add (M.mul s₁ (M.add s₁ M.one)) (M.mul (M.add M.one M.one) s₁))
        rwa [add_zero_m hRCA] at hpos
      exact lt_of_le_of_lt_m hRCA h1' hlt'
    have hlower : M.le (M.mul (M.add s₁ M.one) (M.add (M.add s₁ M.one) M.one))
        (M.mul (M.add M.one M.one) p) := by
      rw [hp2]
      have hmul1 : M.le (M.mul (M.add s₁ M.one) (M.add (M.add s₁ M.one) M.one))
          (M.mul s₂ (M.add (M.add s₁ M.one) M.one)) :=
        mul_le_mul_of_nonneg_right_m hRCA hsle _
      have hmul2 : M.le (M.mul s₂ (M.add (M.add s₁ M.one) M.one))
          (M.mul s₂ (M.add s₂ M.one)) :=
        mul_le_mul_of_nonneg_left_m hRCA (add_le_add_right_m hRCA hsle M.one) s₂
      exact le_trans_m hRCA (le_trans_m hRCA hmul1 hmul2) (le_add_right_m hRCA _ _)
    exact not_lt_of_le_m hRCA hlower hupper
  have hs : M.add a₁ b₁ = M.add a₂ b₂ := by
    rcases lt_trichotomy_m hRCA (M.add a₁ b₁) (M.add a₂ b₂) with hlt | heq | hgt
    · exact False.elim (hs_ne h1 h2 hlt)
    · exact heq
    · exact False.elim (hs_ne h2 h1 hgt)
  have heq : M.add (M.mul (M.add a₁ b₁) (M.add (M.add a₁ b₁) M.one))
        (M.mul (M.add M.one M.one) a₁) =
      M.add (M.mul (M.add a₁ b₁) (M.add (M.add a₁ b₁) M.one))
        (M.mul (M.add M.one M.one) a₂) := by
    calc
      _ = M.mul (M.add M.one M.one) p := h1.symm
      _ = M.add (M.mul (M.add a₂ b₂) (M.add (M.add a₂ b₂) M.one))
            (M.mul (M.add M.one M.one) a₂) := h2
      _ = _ := by rw [hs]
  have ha : a₁ = a₂ := mul_left_cancel_m hRCA (add_left_cancel_m hRCA heq) (zero_lt_two_m hRCA)
  subst ha
  exact ⟨rfl, add_left_cancel_m hRCA hs⟩

private lemma exists_unpair (hRCA : ModelsRCA0 M) (p : M.N) :
    ∃ a b : M.N, IsPair M a b p := by
  obtain ⟨A0, hA0⟩ := M.S_nonempty
  have h := delta00_ind hRCA
    (.bexN 1 (.add (.var 0) .one) (.bexN 2 (.add (.var 0) .one) (fPair (.var 1) (.var 2) (.var 0))))
    0 (fun _ => M.zero) (fun _ => A0) (fun _ => hA0) trivial
    (by
      refine ⟨M.zero, ?_, M.zero, ?_, ?_⟩
      · simp [evalTerm]; exact zero_lt_succ_m hRCA M.zero
      · simp [evalTerm]; exact zero_lt_succ_m hRCA M.zero
      · simp [evalFormula, evalTerm, fPair, tTwo, add_zero_m hRCA, mul_zero_m hRCA, zero_mul_m hRCA])
    (by
      intro n ih
      simp only [evalFormula, evalTerm, fPair, tTwo, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at ih ⊢
      rcases ih with ⟨a, ha, b, hb, hp⟩
      have ha_le : M.le a n := (lt_succ_iff_le hRCA a n).mp ha
      have hb_le : M.le b n := (lt_succ_iff_le hRCA b n).mp hb
      rcases zero_le_m hRCA b with hbpos | hbz
      · rcases exists_add_succ_of_lt hRCA hbpos with ⟨b₀, hb₀⟩
        rw [zero_add_m hRCA] at hb₀
        refine ⟨M.add a M.one, ?_, b₀, ?_, ?_⟩
        · exact lt_succ_of_le_m hRCA (add_le_add_right_m hRCA ha_le M.one)
        · have hb₀_lt : M.lt b₀ b := by rw [← hb₀]; exact lt_succ_self_m hRCA b₀
          exact lt_succ_of_lt_m hRCA (lt_succ_of_lt_m hRCA (lt_of_lt_of_le_m hRCA hb₀_lt hb_le))
        · let := commSemiringOfRCA0 hRCA
          have hp' : (1 + 1) * n = (a + b) * (a + b + 1) + (1 + 1) * a := hp
          have hbe : b₀ + 1 = b := hb₀
          change (1 + 1) * (n + 1) =
            (a + 1 + b₀) * (a + 1 + b₀ + 1) + (1 + 1) * (a + 1)
          have hab : a + 1 + b₀ = a + b := by rw [← hbe]; ring
          rw [hab]
          calc
            (1 + 1) * (n + 1) = (1 + 1) * n + (1 + 1) := by ring
            _ = ((a + b) * (a + b + 1) + (1 + 1) * a) + (1 + 1) := by rw [hp']
            _ = (a + b) * (a + b + 1) + (1 + 1) * (a + 1) := by ring
      · refine ⟨M.zero, ?_, M.add a M.one, ?_, ?_⟩
        · exact zero_lt_succ_m hRCA _
        · exact lt_succ_of_le_m hRCA (add_le_add_right_m hRCA ha_le M.one)
        · let := commSemiringOfRCA0 hRCA
          have hp' : (1 + 1) * n = (a + b) * (a + b + 1) + (1 + 1) * a := hp
          have hbz' : b = 0 := hbz.symm
          rw [hbz'] at hp'
          change (1 + 1) * (n + 1) =
            (0 + (a + 1)) * (0 + (a + 1) + 1) + (1 + 1) * 0
          calc
            (1 + 1) * (n + 1) = (1 + 1) * n + (1 + 1) := by ring
            _ = ((a + 0) * (a + 0 + 1) + (1 + 1) * a) + (1 + 1) := by rw [hp']
            _ = (0 + (a + 1)) * (0 + (a + 1) + 1) + (1 + 1) * 0 := by ring)
    p
  simp only [evalFormula, evalTerm, fPair, tTwo, Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at h
  rcases h with ⟨a, _, b, _, hp⟩
  exact ⟨a, b, hp⟩

private noncomputable def pairM (hRCA : ModelsRCA0 M) (a b : M.N) : M.N :=
  (exists_pair hRCA a b).choose

private lemma isPair_pairM (hRCA : ModelsRCA0 M) (a b : M.N) :
    IsPair M a b (pairM hRCA a b) :=
  (exists_pair hRCA a b).choose_spec

private lemma isPair_iff_eq_pairM (hRCA : ModelsRCA0 M) (a b p : M.N) :
    IsPair M a b p ↔ p = pairM hRCA a b :=
  ⟨fun h => isPair_unique hRCA h (isPair_pairM hRCA a b),
   fun h => h ▸ isPair_pairM hRCA a b⟩

private lemma pairM_inj (hRCA : ModelsRCA0 M) {a₁ b₁ a₂ b₂ : M.N}
    (h : pairM hRCA a₁ b₁ = pairM hRCA a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  isPair_inj hRCA (isPair_pairM hRCA a₁ b₁) (h ▸ isPair_pairM hRCA a₂ b₂)

private lemma pairIn_iff (hRCA : ModelsRCA0 M) (a b : M.N) (X : Set M.N) :
    PairIn M a b X ↔ pairM hRCA a b ∈ X := by
  constructor
  · rintro ⟨p, hp, hmem⟩
    rwa [(isPair_iff_eq_pairM hRCA a b p).mp hp] at hmem
  · intro hmem
    exact ⟨pairM hRCA a b, isPair_pairM hRCA a b, hmem⟩

private noncomputable def fstM (hRCA : ModelsRCA0 M) (p : M.N) : M.N :=
  (exists_unpair hRCA p).choose

private noncomputable def sndM (hRCA : ModelsRCA0 M) (p : M.N) : M.N :=
  (exists_unpair hRCA p).choose_spec.choose

private lemma isPair_fstM_sndM (hRCA : ModelsRCA0 M) (p : M.N) :
    IsPair M (fstM hRCA p) (sndM hRCA p) p :=
  (exists_unpair hRCA p).choose_spec.choose_spec

private lemma pairM_fstM_sndM (hRCA : ModelsRCA0 M) (p : M.N) :
    pairM hRCA (fstM hRCA p) (sndM hRCA p) = p :=
  ((isPair_iff_eq_pairM hRCA _ _ _).mp (isPair_fstM_sndM hRCA p)).symm

private lemma fstM_pairM (hRCA : ModelsRCA0 M) (a b : M.N) :
    fstM hRCA (pairM hRCA a b) = a :=
  (pairM_inj hRCA (pairM_fstM_sndM hRCA (pairM hRCA a b))).1

private lemma sndM_pairM (hRCA : ModelsRCA0 M) (a b : M.N) :
    sndM hRCA (pairM hRCA a b) = b :=
  (pairM_inj hRCA (pairM_fstM_sndM hRCA (pairM hRCA a b))).2

private lemma isTriple_iff (hRCA : ModelsRCA0 M) (a b c q : M.N) :
    IsTriple M a b c q ↔ q = pairM hRCA a (pairM hRCA b c) := by
  constructor
  · rintro ⟨p, hp, hq⟩
    rw [(isPair_iff_eq_pairM hRCA b c p).mp hp] at hq
    exact (isPair_iff_eq_pairM hRCA a (pairM hRCA b c) q).mp hq
  · rintro rfl
    exact ⟨pairM hRCA b c, isPair_pairM hRCA b c, isPair_pairM hRCA a (pairM hRCA b c)⟩

private noncomputable def ratA (hRCA : ModelsRCA0 M) (q : M.N) : M.N := fstM hRCA q
private noncomputable def ratB (hRCA : ModelsRCA0 M) (q : M.N) : M.N := fstM hRCA (sndM hRCA q)
private noncomputable def ratC (hRCA : ModelsRCA0 M) (q : M.N) : M.N := sndM hRCA (sndM hRCA q)
private noncomputable def ratCode (hRCA : ModelsRCA0 M) (a b c : M.N) : M.N :=
  pairM hRCA a (pairM hRCA b c)

private lemma isTriple_rat (hRCA : ModelsRCA0 M) (q : M.N) :
    IsTriple M (ratA hRCA q) (ratB hRCA q) (ratC hRCA q) q := by
  rw [isTriple_iff hRCA]
  unfold ratA ratB ratC
  rw [pairM_fstM_sndM hRCA, pairM_fstM_sndM hRCA]

private lemma isTriple_unique_abc (hRCA : ModelsRCA0 M) {a b c q : M.N}
    (h : IsTriple M a b c q) :
    a = ratA hRCA q ∧ b = ratB hRCA q ∧ c = ratC hRCA q := by
  have h1 := (isTriple_iff hRCA a b c q).mp h
  have h2 := (isTriple_iff hRCA (ratA hRCA q) (ratB hRCA q) (ratC hRCA q) q).mp
    (isTriple_rat hRCA q)
  have ⟨ha, hbc⟩ := pairM_inj hRCA (h1.symm.trans h2)
  have ⟨hb, hc⟩ := pairM_inj hRCA hbc
  exact ⟨ha, hb, hc⟩

end Pairing

section RationalsAndReals

variable {M : L2Structure}

/-- Strict order `q₁ < q₂` on coded rationals in `M`. -/
private def RatLt (M : L2Structure) (q₁ q₂ : M.N) : Prop :=
  ∃ a₁ b₁ c₁ a₂ b₂ c₂ : M.N,
    IsTriple M a₁ b₁ c₁ q₁ ∧ IsTriple M a₂ b₂ c₂ q₂ ∧
    M.lt (M.add (M.mul a₁ (M.add c₂ M.one)) (M.mul b₂ (M.add c₁ M.one)))
      (M.add (M.mul a₂ (M.add c₁ M.one)) (M.mul b₁ (M.add c₂ M.one)))

/-- Non-strict order `q₁ ≤ q₂` on coded rationals in `M`. -/
private def RatLe (M : L2Structure) (q₁ q₂ : M.N) : Prop :=
  ∃ a₁ b₁ c₁ a₂ b₂ c₂ : M.N,
    IsTriple M a₁ b₁ c₁ q₁ ∧ IsTriple M a₂ b₂ c₂ q₂ ∧
    M.le (M.add (M.mul a₁ (M.add c₂ M.one)) (M.mul b₂ (M.add c₁ M.one)))
      (M.add (M.mul a₂ (M.add c₁ M.one)) (M.mul b₁ (M.add c₂ M.one)))

private lemma ratLt_iff (hRCA : ModelsRCA0 M) (q₁ q₂ : M.N) :
    RatLt M q₁ q₂ ↔
      M.lt (M.add (M.mul (ratA hRCA q₁) (M.add (ratC hRCA q₂) M.one))
          (M.mul (ratB hRCA q₂) (M.add (ratC hRCA q₁) M.one)))
        (M.add (M.mul (ratA hRCA q₂) (M.add (ratC hRCA q₁) M.one))
          (M.mul (ratB hRCA q₁) (M.add (ratC hRCA q₂) M.one))) := by
  constructor
  · rintro ⟨a₁, b₁, c₁, a₂, b₂, c₂, h1, h2, hlt⟩
    obtain ⟨rfl, rfl, rfl⟩ := isTriple_unique_abc hRCA h1
    obtain ⟨rfl, rfl, rfl⟩ := isTriple_unique_abc hRCA h2
    exact hlt
  · intro hlt
    exact ⟨_, _, _, _, _, _, isTriple_rat hRCA q₁, isTriple_rat hRCA q₂, hlt⟩

private lemma ratLe_iff (hRCA : ModelsRCA0 M) (q₁ q₂ : M.N) :
    RatLe M q₁ q₂ ↔
      M.le (M.add (M.mul (ratA hRCA q₁) (M.add (ratC hRCA q₂) M.one))
          (M.mul (ratB hRCA q₂) (M.add (ratC hRCA q₁) M.one)))
        (M.add (M.mul (ratA hRCA q₂) (M.add (ratC hRCA q₁) M.one))
          (M.mul (ratB hRCA q₁) (M.add (ratC hRCA q₂) M.one))) := by
  constructor
  · rintro ⟨a₁, b₁, c₁, a₂, b₂, c₂, h1, h2, hle⟩
    obtain ⟨rfl, rfl, rfl⟩ := isTriple_unique_abc hRCA h1
    obtain ⟨rfl, rfl, rfl⟩ := isTriple_unique_abc hRCA h2
    exact hle
  · intro hle
    exact ⟨_, _, _, _, _, _, isTriple_rat hRCA q₁, isTriple_rat hRCA q₂, hle⟩

private lemma ratDistLeInv_iff (hRCA : ModelsRCA0 M) (q₁ q₂ k : M.N) :
    RatDistLeInv M q₁ q₂ k ↔
      let d₁ := M.add (ratC hRCA q₁) M.one
      let d₂ := M.add (ratC hRCA q₂) M.one
      let L := M.add (M.mul (ratA hRCA q₁) d₂) (M.mul (ratB hRCA q₂) d₁)
      let R := M.add (M.mul (ratA hRCA q₂) d₁) (M.mul (ratB hRCA q₁) d₂)
      let D := M.mul d₁ d₂
      let kp := M.add k M.one
      M.le (M.mul L kp) (M.add (M.mul R kp) D) ∧
      M.le (M.mul R kp) (M.add (M.mul L kp) D) := by
  constructor
  · rintro ⟨a₁, b₁, c₁, a₂, b₂, c₂, h1, h2, hcond⟩
    obtain ⟨rfl, rfl, rfl⟩ := isTriple_unique_abc hRCA h1
    obtain ⟨rfl, rfl, rfl⟩ := isTriple_unique_abc hRCA h2
    exact hcond
  · intro hcond
    exact ⟨_, _, _, _, _, _, isTriple_rat hRCA q₁, isTriple_rat hRCA q₂, hcond⟩

private lemma ratAddInvLt_iff (hRCA : ModelsRCA0 M) (q₁ k q₂ : M.N) :
    RatAddInvLt M q₁ k q₂ ↔
      let d₁ := M.add (ratC hRCA q₁) M.one
      let d₂ := M.add (ratC hRCA q₂) M.one
      let L := M.add (M.mul (ratA hRCA q₁) d₂) (M.mul (ratB hRCA q₂) d₁)
      let R := M.add (M.mul (ratA hRCA q₂) d₁) (M.mul (ratB hRCA q₁) d₂)
      let D := M.mul d₁ d₂
      let kp := M.add k M.one
      M.lt (M.add (M.mul L kp) D) (M.mul R kp) := by
  constructor
  · rintro ⟨a₁, b₁, c₁, a₂, b₂, c₂, h1, h2, hcond⟩
    obtain ⟨rfl, rfl, rfl⟩ := isTriple_unique_abc hRCA h1
    obtain ⟨rfl, rfl, rfl⟩ := isTriple_unique_abc hRCA h2
    exact hcond
  · intro hcond
    exact ⟨_, _, _, _, _, _, isTriple_rat hRCA q₁, isTriple_rat hRCA q₂, hcond⟩

private lemma ratLe_refl (hRCA : ModelsRCA0 M) (q : M.N) : RatLe M q q := by
  rw [ratLe_iff hRCA]
  exact le_refl_m _

private lemma ratLe_total (hRCA : ModelsRCA0 M) (q₁ q₂ : M.N) :
    RatLe M q₁ q₂ ∨ RatLe M q₂ q₁ := by
  rw [ratLe_iff hRCA, ratLe_iff hRCA]
  have h := le_total_m hRCA
    (M.add (M.mul (ratA hRCA q₁) (M.add (ratC hRCA q₂) M.one))
      (M.mul (ratB hRCA q₂) (M.add (ratC hRCA q₁) M.one)))
    (M.add (M.mul (ratA hRCA q₂) (M.add (ratC hRCA q₁) M.one))
      (M.mul (ratB hRCA q₁) (M.add (ratC hRCA q₂) M.one)))
  exact h

private lemma not_ratLe_of_ratLt (hRCA : ModelsRCA0 M) {q₁ q₂ : M.N}
    (h : RatLt M q₁ q₂) : ¬ RatLe M q₂ q₁ := by
  rw [ratLt_iff hRCA] at h
  rw [ratLe_iff hRCA]
  exact not_le_of_lt_m hRCA h

private lemma ratLt_of_ratLe_of_ratLt (hRCA : ModelsRCA0 M) {q₁ q₂ q₃ : M.N}
    (h12 : RatLe M q₁ q₂) (h23 : RatLt M q₂ q₃) : RatLt M q₁ q₃ := by
  rw [ratLe_iff hRCA] at h12
  rw [ratLt_iff hRCA] at h23 ⊢
  let a₁ := ratA hRCA q₁; let b₁ := ratB hRCA q₁; let d₁ := M.add (ratC hRCA q₁) M.one
  let a₂ := ratA hRCA q₂; let b₂ := ratB hRCA q₂; let d₂ := M.add (ratC hRCA q₂) M.one
  let a₃ := ratA hRCA q₃; let b₃ := ratB hRCA q₃; let d₃ := M.add (ratC hRCA q₃) M.one
  have hd₁ : M.lt M.zero d₁ := zero_lt_succ_m hRCA _
  have hd₂ : M.lt M.zero d₂ := zero_lt_succ_m hRCA _
  have hd₃ : M.lt M.zero d₃ := zero_lt_succ_m hRCA _
  have h1 := mul_le_mul_of_nonneg_right_m hRCA h12 d₃
  have h2 := mul_lt_mul_of_pos_right_m hRCA h23 hd₁
  have hsum := add_lt_add_of_le_of_lt_m hRCA h1 h2
  have hlhs : M.add (M.mul (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) d₃)
        (M.mul (M.add (M.mul a₂ d₃) (M.mul b₃ d₂)) d₁) =
      M.add (M.mul (M.add (M.mul a₁ d₃) (M.mul b₃ d₁)) d₂)
        (M.add (M.mul (M.mul a₂ d₁) d₃) (M.mul (M.mul b₂ d₁) d₃)) := by
    let := commSemiringOfRCA0 hRCA
    change (a₁ * d₂ + b₂ * d₁) * d₃ + (a₂ * d₃ + b₃ * d₂) * d₁ =
      (a₁ * d₃ + b₃ * d₁) * d₂ + (a₂ * d₁ * d₃ + b₂ * d₁ * d₃)
    ring
  have hrhs : M.add (M.mul (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) d₃)
        (M.mul (M.add (M.mul a₃ d₂) (M.mul b₂ d₃)) d₁) =
      M.add (M.mul (M.add (M.mul a₃ d₁) (M.mul b₁ d₃)) d₂)
        (M.add (M.mul (M.mul a₂ d₁) d₃) (M.mul (M.mul b₂ d₁) d₃)) := by
    let := commSemiringOfRCA0 hRCA
    change (a₂ * d₁ + b₁ * d₂) * d₃ + (a₃ * d₂ + b₂ * d₃) * d₁ =
      (a₃ * d₁ + b₁ * d₃) * d₂ + (a₂ * d₁ * d₃ + b₂ * d₁ * d₃)
    ring
  change M.lt (M.add (M.mul a₁ d₃) (M.mul b₃ d₁)) (M.add (M.mul a₃ d₁) (M.mul b₁ d₃))
  have hsum' : M.lt (M.add (M.mul (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) d₃)
        (M.mul (M.add (M.mul a₂ d₃) (M.mul b₃ d₂)) d₁))
      (M.add (M.mul (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) d₃)
        (M.mul (M.add (M.mul a₃ d₂) (M.mul b₂ d₃)) d₁)) := hsum
  rw [hlhs, hrhs] at hsum'
  exact lt_of_mul_lt_mul_right_m hRCA (lt_of_add_lt_add_right_m hRCA hsum')

private lemma ratLt_of_ratLt_of_ratLe (hRCA : ModelsRCA0 M) {q₁ q₂ q₃ : M.N}
    (h12 : RatLt M q₁ q₂) (h23 : RatLe M q₂ q₃) : RatLt M q₁ q₃ := by
  rw [ratLt_iff hRCA] at h12 ⊢
  rw [ratLe_iff hRCA] at h23
  let a₁ := ratA hRCA q₁; let b₁ := ratB hRCA q₁; let d₁ := M.add (ratC hRCA q₁) M.one
  let a₂ := ratA hRCA q₂; let b₂ := ratB hRCA q₂; let d₂ := M.add (ratC hRCA q₂) M.one
  let a₃ := ratA hRCA q₃; let b₃ := ratB hRCA q₃; let d₃ := M.add (ratC hRCA q₃) M.one
  have hd₃ : M.lt M.zero d₃ := zero_lt_succ_m hRCA _
  have h1 := mul_lt_mul_of_pos_right_m hRCA h12 hd₃
  have h2 := mul_le_mul_of_nonneg_right_m hRCA h23 d₁
  have hsum := add_lt_add_of_lt_of_le_m hRCA h1 h2
  have hlhs : M.add (M.mul (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) d₃)
        (M.mul (M.add (M.mul a₂ d₃) (M.mul b₃ d₂)) d₁) =
      M.add (M.mul (M.add (M.mul a₁ d₃) (M.mul b₃ d₁)) d₂)
        (M.add (M.mul (M.mul a₂ d₁) d₃) (M.mul (M.mul b₂ d₁) d₃)) := by
    let := commSemiringOfRCA0 hRCA
    change (a₁ * d₂ + b₂ * d₁) * d₃ + (a₂ * d₃ + b₃ * d₂) * d₁ =
      (a₁ * d₃ + b₃ * d₁) * d₂ + (a₂ * d₁ * d₃ + b₂ * d₁ * d₃)
    ring
  have hrhs : M.add (M.mul (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) d₃)
        (M.mul (M.add (M.mul a₃ d₂) (M.mul b₂ d₃)) d₁) =
      M.add (M.mul (M.add (M.mul a₃ d₁) (M.mul b₁ d₃)) d₂)
        (M.add (M.mul (M.mul a₂ d₁) d₃) (M.mul (M.mul b₂ d₁) d₃)) := by
    let := commSemiringOfRCA0 hRCA
    change (a₂ * d₁ + b₁ * d₂) * d₃ + (a₃ * d₂ + b₂ * d₃) * d₁ =
      (a₃ * d₁ + b₁ * d₃) * d₂ + (a₂ * d₁ * d₃ + b₂ * d₁ * d₃)
    ring
  change M.lt (M.add (M.mul a₁ d₃) (M.mul b₃ d₁)) (M.add (M.mul a₃ d₁) (M.mul b₁ d₃))
  have hsum' : M.lt (M.add (M.mul (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) d₃)
        (M.mul (M.add (M.mul a₂ d₃) (M.mul b₃ d₂)) d₁))
      (M.add (M.mul (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) d₃)
        (M.mul (M.add (M.mul a₃ d₂) (M.mul b₂ d₃)) d₁)) := hsum
  rw [hlhs, hrhs] at hsum'
  exact lt_of_mul_lt_mul_right_m hRCA (lt_of_add_lt_add_right_m hRCA hsum')

private lemma ratLe_of_ratLt (hRCA : ModelsRCA0 M) {q₁ q₂ : M.N} (h : RatLt M q₁ q₂) :
    RatLe M q₁ q₂ := by
  rw [ratLt_iff hRCA] at h
  rw [ratLe_iff hRCA]
  exact Or.inl h

private lemma ratAddInvLt_mono_left (hRCA : ModelsRCA0 M) {q₁' q₁ k q₂ : M.N}
    (hle : RatLe M q₁' q₁) (hlt : RatAddInvLt M q₁ k q₂) : RatAddInvLt M q₁' k q₂ := by
  rw [ratLe_iff hRCA] at hle
  rw [ratAddInvLt_iff hRCA] at hlt ⊢
  let a₁' := ratA hRCA q₁'; let b₁' := ratB hRCA q₁'; let d₁' := M.add (ratC hRCA q₁') M.one
  let a₁ := ratA hRCA q₁; let b₁ := ratB hRCA q₁; let d₁ := M.add (ratC hRCA q₁) M.one
  let a₂ := ratA hRCA q₂; let b₂ := ratB hRCA q₂; let d₂ := M.add (ratC hRCA q₂) M.one
  let kp := M.add k M.one
  have hd₁' : M.lt M.zero d₁' := zero_lt_succ_m hRCA _
  have h1 := mul_le_mul_of_nonneg_right_m hRCA hle (M.mul d₂ kp)
  have h2 := mul_lt_mul_of_pos_right_m hRCA hlt hd₁'
  have hsum := add_lt_add_of_le_of_lt_m hRCA h1 h2
  have hlhs : M.add (M.mul (M.add (M.mul a₁' d₁) (M.mul b₁ d₁')) (M.mul d₂ kp))
        (M.mul (M.add (M.mul (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) kp) (M.mul d₁ d₂)) d₁') =
      M.add (M.mul (M.add (M.mul (M.add (M.mul a₁' d₂) (M.mul b₂ d₁')) kp) (M.mul d₁' d₂)) d₁)
        (M.mul (M.add (M.mul a₁ d₁') (M.mul b₁ d₁')) (M.mul d₂ kp)) := by
    let := commSemiringOfRCA0 hRCA
    change (a₁' * d₁ + b₁ * d₁') * (d₂ * kp) + ((a₁ * d₂ + b₂ * d₁) * kp + d₁ * d₂) * d₁' =
      ((a₁' * d₂ + b₂ * d₁') * kp + d₁' * d₂) * d₁ + (a₁ * d₁' + b₁ * d₁') * (d₂ * kp)
    ring
  have hrhs : M.add (M.mul (M.add (M.mul a₁ d₁') (M.mul b₁' d₁)) (M.mul d₂ kp))
        (M.mul (M.mul (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) kp) d₁') =
      M.add (M.mul (M.mul (M.add (M.mul a₂ d₁') (M.mul b₁' d₂)) kp) d₁)
        (M.mul (M.add (M.mul a₁ d₁') (M.mul b₁ d₁')) (M.mul d₂ kp)) := by
    let := commSemiringOfRCA0 hRCA
    change (a₁ * d₁' + b₁' * d₁) * (d₂ * kp) + (a₂ * d₁ + b₁ * d₂) * kp * d₁' =
      (a₂ * d₁' + b₁' * d₂) * kp * d₁ + (a₁ * d₁' + b₁ * d₁') * (d₂ * kp)
    ring
  change M.lt (M.add (M.mul (M.add (M.mul a₁' d₂) (M.mul b₂ d₁')) kp) (M.mul d₁' d₂))
    (M.mul (M.add (M.mul a₂ d₁') (M.mul b₁' d₂)) kp)
  have hsum' : M.lt (M.add (M.mul (M.add (M.mul a₁' d₁) (M.mul b₁ d₁')) (M.mul d₂ kp))
        (M.mul (M.add (M.mul (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) kp) (M.mul d₁ d₂)) d₁'))
      (M.add (M.mul (M.add (M.mul a₁ d₁') (M.mul b₁' d₁)) (M.mul d₂ kp))
        (M.mul (M.mul (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) kp) d₁')) := hsum
  rw [hlhs, hrhs] at hsum'
  exact lt_of_mul_lt_mul_right_m hRCA (lt_of_add_lt_add_right_m hRCA hsum')

private lemma ratAddInvLt_mono_right (hRCA : ModelsRCA0 M) {q₁ k q₂ q₂' : M.N}
    (hlt : RatAddInvLt M q₁ k q₂) (hle : RatLe M q₂ q₂') : RatAddInvLt M q₁ k q₂' := by
  rw [ratLe_iff hRCA] at hle
  rw [ratAddInvLt_iff hRCA] at hlt ⊢
  let a₁ := ratA hRCA q₁; let b₁ := ratB hRCA q₁; let d₁ := M.add (ratC hRCA q₁) M.one
  let a₂ := ratA hRCA q₂; let b₂ := ratB hRCA q₂; let d₂ := M.add (ratC hRCA q₂) M.one
  let a₂' := ratA hRCA q₂'; let b₂' := ratB hRCA q₂'; let d₂' := M.add (ratC hRCA q₂') M.one
  let kp := M.add k M.one
  have hd₂' : M.lt M.zero d₂' := zero_lt_succ_m hRCA _
  have h1 := mul_lt_mul_of_pos_right_m hRCA hlt hd₂'
  have h2 := mul_le_mul_of_nonneg_right_m hRCA hle (M.mul d₁ kp)
  have hsum := add_lt_add_of_lt_of_le_m hRCA h1 h2
  have hlhs : M.add (M.mul (M.add (M.mul (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) kp) (M.mul d₁ d₂)) d₂')
        (M.mul (M.add (M.mul a₂ d₂') (M.mul b₂' d₂)) (M.mul d₁ kp)) =
      M.add (M.mul (M.add (M.mul (M.add (M.mul a₁ d₂') (M.mul b₂' d₁)) kp) (M.mul d₁ d₂')) d₂)
        (M.mul (M.add (M.mul a₂ d₂') (M.mul b₂ d₂')) (M.mul d₁ kp)) := by
    let := commSemiringOfRCA0 hRCA
    change ((a₁ * d₂ + b₂ * d₁) * kp + d₁ * d₂) * d₂' + (a₂ * d₂' + b₂' * d₂) * (d₁ * kp) =
      ((a₁ * d₂' + b₂' * d₁) * kp + d₁ * d₂') * d₂ + (a₂ * d₂' + b₂ * d₂') * (d₁ * kp)
    ring
  have hrhs : M.add (M.mul (M.mul (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) kp) d₂')
        (M.mul (M.add (M.mul a₂' d₂) (M.mul b₂ d₂')) (M.mul d₁ kp)) =
      M.add (M.mul (M.mul (M.add (M.mul a₂' d₁) (M.mul b₁ d₂')) kp) d₂)
        (M.mul (M.add (M.mul a₂ d₂') (M.mul b₂ d₂')) (M.mul d₁ kp)) := by
    let := commSemiringOfRCA0 hRCA
    change (a₂ * d₁ + b₁ * d₂) * kp * d₂' + (a₂' * d₂ + b₂ * d₂') * (d₁ * kp) =
      (a₂' * d₁ + b₁ * d₂') * kp * d₂ + (a₂ * d₂' + b₂ * d₂') * (d₁ * kp)
    ring
  change M.lt (M.add (M.mul (M.add (M.mul a₁ d₂') (M.mul b₂' d₁)) kp) (M.mul d₁ d₂'))
    (M.mul (M.add (M.mul a₂' d₁) (M.mul b₁ d₂')) kp)
  have hsum' : M.lt (M.add (M.mul (M.add (M.mul (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) kp) (M.mul d₁ d₂)) d₂')
        (M.mul (M.add (M.mul a₂ d₂') (M.mul b₂' d₂)) (M.mul d₁ kp)))
      (M.add (M.mul (M.mul (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) kp) d₂')
        (M.mul (M.add (M.mul a₂' d₂) (M.mul b₂ d₂')) (M.mul d₁ kp))) := hsum
  rw [hlhs, hrhs] at hsum'
  exact lt_of_mul_lt_mul_right_m hRCA (lt_of_add_lt_add_right_m hRCA hsum')

private lemma ratLtReal_mono (hRCA : ModelsRCA0 M) {a' a : M.N} {x : Set M.N}
    (hle : RatLe M a' a) (h : RatLtReal M a x) : RatLtReal M a' x := by
  rcases h with ⟨k, r, hxr, hlt⟩
  exact ⟨k, r, hxr, ratAddInvLt_mono_left hRCA hle hlt⟩

private lemma realLtRat_mono (hRCA : ModelsRCA0 M) {x : Set M.N} {b b' : M.N}
    (h : RealLtRat M x b) (hle : RatLe M b b') : RealLtRat M x b' := by
  rcases h with ⟨k, r, hxr, hlt⟩
  exact ⟨k, r, hxr, ratAddInvLt_mono_right hRCA hlt hle⟩

private lemma ratLt_of_ratAddInvLt_of_ratDistLeInv (hRCA : ModelsRCA0 M) {a r₁ r k : M.N}
    (hlt : RatAddInvLt M a k r₁) (hdist : RatDistLeInv M r₁ r k) : RatLt M a r := by
  rw [ratAddInvLt_iff hRCA] at hlt
  rw [ratDistLeInv_iff hRCA] at hdist
  rw [ratLt_iff hRCA]
  let aa := ratA hRCA a; let ba := ratB hRCA a; let da := M.add (ratC hRCA a) M.one
  let a₁ := ratA hRCA r₁; let b₁ := ratB hRCA r₁; let d₁ := M.add (ratC hRCA r₁) M.one
  let ar := ratA hRCA r; let br := ratB hRCA r; let dr := M.add (ratC hRCA r) M.one
  let kp := M.add k M.one
  have hdr : M.lt M.zero dr := zero_lt_succ_m hRCA _
  have h1 := mul_lt_mul_of_pos_right_m hRCA hlt hdr
  have h2 := mul_le_mul_of_nonneg_right_m hRCA hdist.1 da
  have hsum := add_lt_add_of_lt_of_le_m hRCA h1 h2
  have hlhs : M.add (M.mul (M.add (M.mul (M.add (M.mul aa d₁) (M.mul b₁ da)) kp) (M.mul da d₁)) dr)
        (M.mul (M.mul (M.add (M.mul a₁ dr) (M.mul br d₁)) kp) da) =
      M.add (M.mul (M.add (M.mul aa dr) (M.mul br da)) (M.mul d₁ kp))
        (M.add (M.mul (M.mul (M.add (M.mul a₁ dr) (M.mul b₁ dr)) da) kp) (M.mul (M.mul da d₁) dr)) := by
    let := commSemiringOfRCA0 hRCA
    change ((aa * d₁ + b₁ * da) * kp + da * d₁) * dr + (a₁ * dr + br * d₁) * kp * da =
      (aa * dr + br * da) * (d₁ * kp) + ((a₁ * dr + b₁ * dr) * da * kp + da * d₁ * dr)
    ring
  have hrhs : M.add (M.mul (M.mul (M.add (M.mul a₁ da) (M.mul ba d₁)) kp) dr)
        (M.mul (M.add (M.mul (M.add (M.mul ar d₁) (M.mul b₁ dr)) kp) (M.mul d₁ dr)) da) =
      M.add (M.mul (M.add (M.mul ar da) (M.mul ba dr)) (M.mul d₁ kp))
        (M.add (M.mul (M.mul (M.add (M.mul a₁ dr) (M.mul b₁ dr)) da) kp) (M.mul (M.mul da d₁) dr)) := by
    let := commSemiringOfRCA0 hRCA
    change (a₁ * da + ba * d₁) * kp * dr + ((ar * d₁ + b₁ * dr) * kp + d₁ * dr) * da =
      (ar * da + ba * dr) * (d₁ * kp) + ((a₁ * dr + b₁ * dr) * da * kp + da * d₁ * dr)
    ring
  change M.lt (M.add (M.mul aa dr) (M.mul br da)) (M.add (M.mul ar da) (M.mul ba dr))
  have hsum' : M.lt (M.add (M.mul (M.add (M.mul (M.add (M.mul aa d₁) (M.mul b₁ da)) kp) (M.mul da d₁)) dr)
        (M.mul (M.mul (M.add (M.mul a₁ dr) (M.mul br d₁)) kp) da))
      (M.add (M.mul (M.mul (M.add (M.mul a₁ da) (M.mul ba d₁)) kp) dr)
        (M.mul (M.add (M.mul (M.add (M.mul ar d₁) (M.mul b₁ dr)) kp) (M.mul d₁ dr)) da)) := hsum
  rw [hlhs, hrhs] at hsum'
  exact lt_of_mul_lt_mul_right_m hRCA (lt_of_add_lt_add_right_m hRCA hsum')

private lemma ratLt_of_ratDistLeInv_of_ratAddInvLt (hRCA : ModelsRCA0 M) {r₂ r b k : M.N}
    (hdist : RatDistLeInv M r₂ r k) (hlt : RatAddInvLt M r₂ k b) : RatLt M r b := by
  rw [ratDistLeInv_iff hRCA] at hdist
  rw [ratAddInvLt_iff hRCA] at hlt
  rw [ratLt_iff hRCA]
  let a₂ := ratA hRCA r₂; let b₂ := ratB hRCA r₂; let d₂ := M.add (ratC hRCA r₂) M.one
  let ar := ratA hRCA r; let br := ratB hRCA r; let dr := M.add (ratC hRCA r) M.one
  let ab := ratA hRCA b; let bb := ratB hRCA b; let db := M.add (ratC hRCA b) M.one
  let kp := M.add k M.one
  have hdr : M.lt M.zero dr := zero_lt_succ_m hRCA _
  have h1 := mul_le_mul_of_nonneg_right_m hRCA hdist.2 db
  have h2 := mul_lt_mul_of_pos_right_m hRCA hlt hdr
  have hsum := add_lt_add_of_le_of_lt_m hRCA h1 h2
  have hlhs : M.add (M.mul (M.mul (M.add (M.mul ar d₂) (M.mul b₂ dr)) kp) db)
        (M.mul (M.add (M.mul (M.add (M.mul a₂ db) (M.mul bb d₂)) kp) (M.mul d₂ db)) dr) =
      M.add (M.mul (M.add (M.mul ar db) (M.mul bb dr)) (M.mul d₂ kp))
        (M.add (M.mul (M.mul (M.add (M.mul a₂ dr) (M.mul b₂ dr)) db) kp) (M.mul (M.mul d₂ db) dr)) := by
    let := commSemiringOfRCA0 hRCA
    change (ar * d₂ + b₂ * dr) * kp * db + ((a₂ * db + bb * d₂) * kp + d₂ * db) * dr =
      (ar * db + bb * dr) * (d₂ * kp) + ((a₂ * dr + b₂ * dr) * db * kp + d₂ * db * dr)
    ring
  have hrhs : M.add (M.mul (M.add (M.mul (M.add (M.mul a₂ dr) (M.mul br d₂)) kp) (M.mul d₂ dr)) db)
        (M.mul (M.mul (M.add (M.mul ab d₂) (M.mul b₂ db)) kp) dr) =
      M.add (M.mul (M.add (M.mul ab dr) (M.mul br db)) (M.mul d₂ kp))
        (M.add (M.mul (M.mul (M.add (M.mul a₂ dr) (M.mul b₂ dr)) db) kp) (M.mul (M.mul d₂ db) dr)) := by
    let := commSemiringOfRCA0 hRCA
    change ((a₂ * dr + br * d₂) * kp + d₂ * dr) * db + (ab * d₂ + b₂ * db) * kp * dr =
      (ab * dr + br * db) * (d₂ * kp) + ((a₂ * dr + b₂ * dr) * db * kp + d₂ * db * dr)
    ring
  change M.lt (M.add (M.mul ar db) (M.mul bb dr)) (M.add (M.mul ab dr) (M.mul br db))
  have hsum' : M.lt (M.add (M.mul (M.mul (M.add (M.mul ar d₂) (M.mul b₂ dr)) kp) db)
        (M.mul (M.add (M.mul (M.add (M.mul a₂ db) (M.mul bb d₂)) kp) (M.mul d₂ db)) dr))
      (M.add (M.mul (M.add (M.mul (M.add (M.mul a₂ dr) (M.mul br d₂)) kp) (M.mul d₂ dr)) db)
        (M.mul (M.mul (M.add (M.mul ab d₂) (M.mul b₂ db)) kp) dr)) := hsum
  rw [hlhs, hrhs] at hsum'
  exact lt_of_mul_lt_mul_right_m hRCA (lt_of_add_lt_add_right_m hRCA hsum')

private lemma ratLt_of_ratLtReal_of_realLtRat (hRCA : ModelsRCA0 M) {x : Set M.N} {a b : M.N}
    (hx : IsReal M x) (ha : RatLtReal M a x) (hb : RealLtRat M x b) : RatLt M a b := by
  rcases ha with ⟨k₁, r₁, hr₁, hlt₁⟩
  rcases hb with ⟨k₂, r₂, hr₂, hlt₂⟩
  rcases (hx.2.1 (M.add k₁ k₂)).exists with ⟨r, hr⟩
  have hd₁ : RatDistLeInv M r₁ r k₁ := hx.2.2 k₁ k₂ r₁ r hr₁ hr
  have hr' : PairIn M (M.add k₂ k₁) r x := by rw [add_comm_m hRCA k₂ k₁]; exact hr
  have hd₂ : RatDistLeInv M r₂ r k₂ := hx.2.2 k₂ k₁ r₂ r hr₂ hr'
  have har : RatLt M a r := ratLt_of_ratAddInvLt_of_ratDistLeInv hRCA hlt₁ hd₁
  have hrb : RatLt M r b := ratLt_of_ratDistLeInv_of_ratAddInvLt hRCA hd₂ hlt₂
  exact ratLt_of_ratLt_of_ratLe hRCA har (ratLe_of_ratLt hRCA hrb)

private lemma exists_rat_bounds (hRCA : ModelsRCA0 M) {x : Set M.N} (hx : IsReal M x) :
    ∃ c d : M.N, RatLtReal M c x ∧ RealLtRat M x d := by
  rcases (hx.2.1 M.zero).exists with ⟨r, hr⟩
  let a := ratA hRCA r
  let b := ratB hRCA r
  let c := ratC hRCA r
  let d := M.add c M.one
  let two := M.add M.one M.one
  let q_lo := ratCode hRCA a (M.add b (M.mul two d)) c
  let q_hi := ratCode hRCA (M.add a (M.mul two d)) b c
  have hlo : RatAddInvLt M q_lo M.zero r := by
    refine ⟨a, M.add b (M.mul two d), c, a, b, c,
      (isTriple_iff hRCA _ _ _ _).mpr rfl, isTriple_rat hRCA r, ?_⟩
    dsimp only
    have heq : M.mul (M.add (M.mul a d) (M.mul (M.add b (M.mul two d)) d)) (M.add M.zero M.one) =
        M.add (M.add (M.mul (M.add (M.mul a d) (M.mul b d)) (M.add M.zero M.one)) (M.mul d d))
          (M.mul d d) := by
      let := commSemiringOfRCA0 hRCA
      change (a * d + (b + (1 + 1) * d) * d) * (0 + 1) =
        ((a * d + b * d) * (0 + 1) + d * d) + d * d
      ring
    rw [heq]
    have hpos : M.lt M.zero (M.mul d d) :=
      mul_pos_m hRCA (zero_lt_succ_m hRCA c) (zero_lt_succ_m hRCA c)
    have h2 := add_lt_add_left_m hRCA hpos
      (M.add (M.mul (M.add (M.mul a d) (M.mul b d)) (M.add M.zero M.one)) (M.mul d d))
    rwa [add_zero_m hRCA] at h2
  have hhi : RatAddInvLt M r M.zero q_hi := by
    refine ⟨a, b, c, M.add a (M.mul two d), b, c,
      isTriple_rat hRCA r, (isTriple_iff hRCA _ _ _ _).mpr rfl, ?_⟩
    dsimp only
    have heq : M.mul (M.add (M.mul (M.add a (M.mul two d)) d) (M.mul b d)) (M.add M.zero M.one) =
        M.add (M.add (M.mul (M.add (M.mul a d) (M.mul b d)) (M.add M.zero M.one)) (M.mul d d))
          (M.mul d d) := by
      let := commSemiringOfRCA0 hRCA
      change ((a + (1 + 1) * d) * d + b * d) * (0 + 1) =
        ((a * d + b * d) * (0 + 1) + d * d) + d * d
      ring
    rw [heq]
    have hpos : M.lt M.zero (M.mul d d) :=
      mul_pos_m hRCA (zero_lt_succ_m hRCA c) (zero_lt_succ_m hRCA c)
    have h2 := add_lt_add_left_m hRCA hpos
      (M.add (M.mul (M.add (M.mul a d) (M.mul b d)) (M.add M.zero M.one)) (M.mul d d))
    rwa [add_zero_m hRCA] at h2
  exact ⟨q_lo, q_hi, ⟨M.zero, r, hr, hlo⟩, ⟨M.zero, r, hr, hhi⟩⟩

private lemma exists_rat_between_left (hRCA : ModelsRCA0 M) {x : Set M.N} {a : M.N}
    (ha : RatLtReal M a x) : ∃ c : M.N, RatLt M a c ∧ RatLtReal M c x := by
  rcases ha with ⟨k, r, hxr, hlt⟩
  rw [ratAddInvLt_iff hRCA] at hlt
  let a₁ := ratA hRCA a; let b₁ := ratB hRCA a; let c₁ := ratC hRCA a; let d₁ := M.add c₁ M.one
  let a₂ := ratA hRCA r; let b₂ := ratB hRCA r; let c₂ := ratC hRCA r; let d₂ := M.add c₂ M.one
  let kp := M.add k M.one
  let two := M.add M.one M.one
  let scale := M.mul (M.mul two d₂) kp
  have hscale_pos : M.lt M.zero scale :=
    mul_pos_m hRCA (mul_pos_m hRCA (zero_lt_two_m hRCA) (zero_lt_succ_m hRCA c₂))
      (zero_lt_succ_m hRCA k)
  have hd_pos : M.lt M.zero (M.mul d₁ scale) := mul_pos_m hRCA (zero_lt_succ_m hRCA c₁) hscale_pos
  rcases exists_add_succ_of_lt hRCA hd_pos with ⟨c_new, hc_new⟩
  rw [zero_add_m hRCA] at hc_new
  let q_new := ratCode hRCA (M.add (M.mul a₁ scale) M.one) (M.mul b₁ scale) c_new
  refine ⟨q_new, ?_, ?_⟩
  · refine ⟨a₁, b₁, c₁, M.add (M.mul a₁ scale) M.one, M.mul b₁ scale, c_new,
      isTriple_rat hRCA a, (isTriple_iff hRCA _ _ _ _).mpr rfl, ?_⟩
    rw [hc_new]
    have heq : M.add (M.mul (M.add (M.mul a₁ scale) M.one) d₁) (M.mul b₁ (M.mul d₁ scale)) =
        M.add (M.add (M.mul a₁ (M.mul d₁ scale)) (M.mul (M.mul b₁ scale) d₁)) d₁ := by
      let := commSemiringOfRCA0 hRCA
      change (a₁ * scale + 1) * d₁ + b₁ * (d₁ * scale) =
        (a₁ * (d₁ * scale) + b₁ * scale * d₁) + d₁
      ring
    rw [heq]
    have h2 := add_lt_add_left_m hRCA (zero_lt_succ_m hRCA c₁)
      (M.add (M.mul a₁ (M.mul d₁ scale)) (M.mul (M.mul b₁ scale) d₁))
    rwa [add_zero_m hRCA] at h2
  · refine ⟨k, r, hxr, M.add (M.mul a₁ scale) M.one, M.mul b₁ scale, c_new, a₂, b₂, c₂,
      (isTriple_iff hRCA _ _ _ _).mpr rfl, isTriple_rat hRCA r, ?_⟩
    dsimp only
    rw [hc_new]
    let L := M.add (M.mul a₁ d₂) (M.mul b₂ d₁)
    let R := M.add (M.mul a₂ d₁) (M.mul b₁ d₂)
    let D := M.mul d₁ d₂
    have hlt_le : M.le (M.add (M.add (M.mul L kp) D) M.one) (M.mul R kp) :=
      succ_le_of_lt_m hRCA hlt
    have hmul : M.le (M.mul (M.add (M.add (M.mul L kp) D) M.one) scale)
        (M.mul (M.mul R kp) scale) :=
      mul_le_mul_of_nonneg_right_m hRCA hlt_le scale
    have hstrict : M.lt (M.add (M.mul (M.add (M.mul L kp) D) scale) (M.mul d₂ kp))
        (M.mul (M.add (M.add (M.mul L kp) D) M.one) scale) := by
      have heq1 : M.mul (M.add (M.add (M.mul L kp) D) M.one) scale =
          M.add (M.add (M.mul (M.add (M.mul L kp) D) scale) (M.mul d₂ kp)) (M.mul d₂ kp) := by
        let := commSemiringOfRCA0 hRCA
        change ((L * kp + D) + 1) * ((1 + 1) * d₂ * kp) =
          ((L * kp + D) * ((1 + 1) * d₂ * kp) + d₂ * kp) + d₂ * kp
        ring
      rw [heq1]
      have hpos := mul_pos_m hRCA (zero_lt_succ_m hRCA c₂) (zero_lt_succ_m hRCA k)
      have h2 := add_lt_add_left_m hRCA hpos (M.add (M.mul (M.add (M.mul L kp) D) scale) (M.mul d₂ kp))
      rwa [add_zero_m hRCA] at h2
    have hcomb := lt_of_lt_of_le_m hRCA hstrict hmul
    have hlhs : M.add (M.mul (M.add (M.mul (M.add (M.mul a₁ scale) M.one) d₂)
          (M.mul b₂ (M.mul d₁ scale))) kp) (M.mul (M.mul d₁ scale) d₂) =
        M.add (M.mul (M.add (M.mul L kp) D) scale) (M.mul d₂ kp) := by
      let := commSemiringOfRCA0 hRCA
      change ((a₁ * scale + 1) * d₂ + b₂ * (d₁ * scale)) * kp + d₁ * scale * d₂ =
        ((a₁ * d₂ + b₂ * d₁) * kp + d₁ * d₂) * scale + d₂ * kp
      ring
    have hrhs : M.mul (M.add (M.mul a₂ (M.mul d₁ scale)) (M.mul (M.mul b₁ scale) d₂)) kp =
        M.mul (M.mul R kp) scale := by
      let := commSemiringOfRCA0 hRCA
      change (a₂ * (d₁ * scale) + b₁ * scale * d₂) * kp = (a₂ * d₁ + b₁ * d₂) * kp * scale
      ring
    rw [hlhs, hrhs]
    exact hcomb

private lemma exists_rat_between_right (hRCA : ModelsRCA0 M) {x : Set M.N} {b : M.N}
    (hb : RealLtRat M x b) : ∃ d : M.N, RealLtRat M x d ∧ RatLt M d b := by
  rcases hb with ⟨k, r, hxr, hlt⟩
  rw [ratAddInvLt_iff hRCA] at hlt
  let a₁ := ratA hRCA r; let b₁ := ratB hRCA r; let c₁ := ratC hRCA r; let d₁ := M.add c₁ M.one
  let a₂ := ratA hRCA b; let b₂ := ratB hRCA b; let c₂ := ratC hRCA b; let d₂ := M.add c₂ M.one
  let kp := M.add k M.one
  let two := M.add M.one M.one
  let scale := M.mul (M.mul two d₁) kp
  have hscale_pos : M.lt M.zero scale :=
    mul_pos_m hRCA (mul_pos_m hRCA (zero_lt_two_m hRCA) (zero_lt_succ_m hRCA c₁))
      (zero_lt_succ_m hRCA k)
  have hd_pos : M.lt M.zero (M.mul d₂ scale) := mul_pos_m hRCA (zero_lt_succ_m hRCA c₂) hscale_pos
  rcases exists_add_succ_of_lt hRCA hd_pos with ⟨c_new, hc_new⟩
  rw [zero_add_m hRCA] at hc_new
  let q_new := ratCode hRCA (M.mul a₂ scale) (M.add (M.mul b₂ scale) M.one) c_new
  refine ⟨q_new, ?_, ?_⟩
  · refine ⟨k, r, hxr, a₁, b₁, c₁, M.mul a₂ scale, M.add (M.mul b₂ scale) M.one, c_new,
      isTriple_rat hRCA r, (isTriple_iff hRCA _ _ _ _).mpr rfl, ?_⟩
    dsimp only
    rw [hc_new]
    let L := M.add (M.mul a₁ d₂) (M.mul b₂ d₁)
    let R := M.add (M.mul a₂ d₁) (M.mul b₁ d₂)
    let D := M.mul d₁ d₂
    have hlt_le : M.le (M.add (M.add (M.mul L kp) D) M.one) (M.mul R kp) :=
      succ_le_of_lt_m hRCA hlt
    have hmul : M.le (M.mul (M.add (M.add (M.mul L kp) D) M.one) scale)
        (M.mul (M.mul R kp) scale) :=
      mul_le_mul_of_nonneg_right_m hRCA hlt_le scale
    have hstrict : M.lt (M.add (M.mul (M.add (M.mul L kp) D) scale) (M.mul d₁ kp))
        (M.mul (M.add (M.add (M.mul L kp) D) M.one) scale) := by
      have heq1 : M.mul (M.add (M.add (M.mul L kp) D) M.one) scale =
          M.add (M.add (M.mul (M.add (M.mul L kp) D) scale) (M.mul d₁ kp)) (M.mul d₁ kp) := by
        let := commSemiringOfRCA0 hRCA
        change ((L * kp + D) + 1) * ((1 + 1) * d₁ * kp) =
          ((L * kp + D) * ((1 + 1) * d₁ * kp) + d₁ * kp) + d₁ * kp
        ring
      rw [heq1]
      have hpos := mul_pos_m hRCA (zero_lt_succ_m hRCA c₁) (zero_lt_succ_m hRCA k)
      have h2 := add_lt_add_left_m hRCA hpos (M.add (M.mul (M.add (M.mul L kp) D) scale) (M.mul d₁ kp))
      rwa [add_zero_m hRCA] at h2
    have hcomb := lt_of_lt_of_le_m hRCA hstrict hmul
    have hlhs : M.add (M.mul (M.add (M.mul a₁ (M.mul d₂ scale))
          (M.mul (M.add (M.mul b₂ scale) M.one) d₁)) kp) (M.mul d₁ (M.mul d₂ scale)) =
        M.add (M.mul (M.add (M.mul L kp) D) scale) (M.mul d₁ kp) := by
      let := commSemiringOfRCA0 hRCA
      change (a₁ * (d₂ * scale) + (b₂ * scale + 1) * d₁) * kp + d₁ * (d₂ * scale) =
        ((a₁ * d₂ + b₂ * d₁) * kp + d₁ * d₂) * scale + d₁ * kp
      ring
    have hrhs : M.mul (M.add (M.mul (M.mul a₂ scale) d₁) (M.mul b₁ (M.mul d₂ scale))) kp =
        M.mul (M.mul R kp) scale := by
      let := commSemiringOfRCA0 hRCA
      change (a₂ * scale * d₁ + b₁ * (d₂ * scale)) * kp = (a₂ * d₁ + b₁ * d₂) * kp * scale
      ring
    rw [hlhs, hrhs]
    exact hcomb
  · refine ⟨M.mul a₂ scale, M.add (M.mul b₂ scale) M.one, c_new, a₂, b₂, c₂,
      (isTriple_iff hRCA _ _ _ _).mpr rfl, isTriple_rat hRCA b, ?_⟩
    rw [hc_new]
    have heq : M.add (M.mul a₂ (M.mul d₂ scale)) (M.mul (M.add (M.mul b₂ scale) M.one) d₂) =
        M.add (M.add (M.mul (M.mul a₂ scale) d₂) (M.mul b₂ (M.mul d₂ scale))) d₂ := by
      let := commSemiringOfRCA0 hRCA
      change a₂ * (d₂ * scale) + (b₂ * scale + 1) * d₂ =
        (a₂ * scale * d₂ + b₂ * (d₂ * scale)) + d₂
      ring
    rw [heq]
    have h2 := add_lt_add_left_m hRCA (zero_lt_succ_m hRCA c₂)
      (M.add (M.mul (M.mul a₂ scale) d₂) (M.mul b₂ (M.mul d₂ scale)))
    rwa [add_zero_m hRCA] at h2

private lemma ratLtReal_or_realLtRat (hRCA : ModelsRCA0 M) {x : Set M.N} {a c : M.N}
    (hx : IsReal M x) (hac : RatLt M a c) :
    RatLtReal M a x ∨ RealLtRat M x c := by
  by_cases ha : RatLtReal M a x
  · exact Or.inl ha
  · right
    rw [ratLt_iff hRCA] at hac
    let a₁ := ratA hRCA a; let b₁ := ratB hRCA a; let d₁ := M.add (ratC hRCA a) M.one
    let a₂ := ratA hRCA c; let b₂ := ratB hRCA c; let d₂ := M.add (ratC hRCA c) M.one
    let D := M.mul d₁ d₂
    let two := M.add M.one M.one
    let K := M.mul two D
    let kp := M.add K M.one
    rcases (hx.2.1 K).exists with ⟨r, hr⟩
    refine ⟨K, r, hr, ?_⟩
    have hnot_ar : ¬ RatAddInvLt M a K r := fun h => ha ⟨K, r, hr, h⟩
    rw [ratAddInvLt_iff hRCA] at hnot_ar ⊢
    let a₃ := ratA hRCA r; let b₃ := ratB hRCA r; let d₃ := M.add (ratC hRCA r) M.one
    have hle_ar : M.le (M.mul (M.add (M.mul a₃ d₁) (M.mul b₁ d₃)) kp)
        (M.add (M.mul (M.add (M.mul a₁ d₃) (M.mul b₃ d₁)) kp) (M.mul d₁ d₃)) :=
      le_of_not_lt_m hRCA hnot_ar
    have hle_ac : M.le (M.add (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) M.one)
        (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) :=
      succ_le_of_lt_m hRCA hac
    have hstep1 := mul_le_mul_of_nonneg_right_m hRCA hle_ar d₂
    have hstep2 := mul_le_mul_of_nonneg_right_m hRCA hle_ac (M.mul d₃ kp)
    have hsum := add_le_add_m hRCA hstep1 hstep2
    let C := M.add (M.mul (M.mul a₁ d₂) (M.mul d₃ kp)) (M.mul (M.mul b₁ d₂) (M.mul d₃ kp))
    have hlhs : M.add (M.mul (M.mul (M.add (M.mul a₃ d₁) (M.mul b₁ d₃)) kp) d₂)
          (M.mul (M.add (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) M.one) (M.mul d₃ kp)) =
        M.add (M.add (M.mul (M.mul (M.add (M.mul a₃ d₂) (M.mul b₂ d₃)) kp) d₁) (M.mul d₃ kp)) C := by
      let := commSemiringOfRCA0 hRCA
      change (a₃ * d₁ + b₁ * d₃) * kp * d₂ + ((a₁ * d₂ + b₂ * d₁) + 1) * (d₃ * kp) =
        ((a₃ * d₂ + b₂ * d₃) * kp * d₁ + d₃ * kp) + (a₁ * d₂ * (d₃ * kp) + b₁ * d₂ * (d₃ * kp))
      ring
    have hrhs : M.add (M.mul (M.add (M.mul (M.add (M.mul a₁ d₃) (M.mul b₃ d₁)) kp) (M.mul d₁ d₃)) d₂)
          (M.mul (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) (M.mul d₃ kp)) =
        M.add (M.add (M.mul (M.mul (M.add (M.mul a₂ d₃) (M.mul b₃ d₂)) kp) d₁) (M.mul D d₃)) C := by
      let := commSemiringOfRCA0 hRCA
      change ((a₁ * d₃ + b₃ * d₁) * kp + d₁ * d₃) * d₂ + (a₂ * d₁ + b₁ * d₂) * (d₃ * kp) =
        ((a₂ * d₃ + b₃ * d₂) * kp * d₁ + (d₁ * d₂) * d₃) +
          (a₁ * d₂ * (d₃ * kp) + b₁ * d₂ * (d₃ * kp))
      ring
    have hsum' : M.le (M.add (M.mul (M.mul (M.add (M.mul a₃ d₁) (M.mul b₁ d₃)) kp) d₂)
          (M.mul (M.add (M.add (M.mul a₁ d₂) (M.mul b₂ d₁)) M.one) (M.mul d₃ kp)))
        (M.add (M.mul (M.add (M.mul (M.add (M.mul a₁ d₃) (M.mul b₃ d₁)) kp) (M.mul d₁ d₃)) d₂)
          (M.mul (M.add (M.mul a₂ d₁) (M.mul b₁ d₂)) (M.mul d₃ kp))) := hsum
    rw [hlhs, hrhs] at hsum'
    have hcancel := le_of_add_le_add_right_m hRCA hsum'
    have hkp_gt : M.lt (M.add (M.mul D d₃) (M.mul D d₃)) (M.mul d₃ kp) := by
      have heq : M.mul d₃ kp = M.add (M.add (M.mul D d₃) (M.mul D d₃)) d₃ := by
        let := commSemiringOfRCA0 hRCA
        change d₃ * ((1 + 1) * D + 1) = (D * d₃ + D * d₃) + d₃
        ring
      rw [heq]
      have h2 := add_lt_add_left_m hRCA (zero_lt_succ_m hRCA (ratC hRCA r))
        (M.add (M.mul D d₃) (M.mul D d₃))
      rwa [add_zero_m hRCA] at h2
    have hstrict : M.lt (M.add (M.mul (M.add (M.mul (M.add (M.mul a₃ d₂) (M.mul b₂ d₃)) kp)
          (M.mul d₂ d₃)) d₁) (M.mul D d₃))
        (M.add (M.mul (M.mul (M.add (M.mul a₃ d₂) (M.mul b₂ d₃)) kp) d₁) (M.mul d₃ kp)) := by
      have heq : M.add (M.mul (M.add (M.mul (M.add (M.mul a₃ d₂) (M.mul b₂ d₃)) kp)
            (M.mul d₂ d₃)) d₁) (M.mul D d₃) =
          M.add (M.mul (M.mul (M.add (M.mul a₃ d₂) (M.mul b₂ d₃)) kp) d₁)
            (M.add (M.mul D d₃) (M.mul D d₃)) := by
        let := commSemiringOfRCA0 hRCA
        change ((a₃ * d₂ + b₂ * d₃) * kp + d₂ * d₃) * d₁ + (d₁ * d₂) * d₃ =
          (a₃ * d₂ + b₂ * d₃) * kp * d₁ + ((d₁ * d₂) * d₃ + (d₁ * d₂) * d₃)
        ring
      rw [heq]
      exact add_lt_add_left_m hRCA hkp_gt _
    have hfinal := lt_of_lt_of_le_m hRCA hstrict hcancel
    change M.lt (M.add (M.mul (M.add (M.mul a₃ d₂) (M.mul b₂ d₃)) kp) (M.mul d₃ d₂))
      (M.mul (M.add (M.mul a₂ d₃) (M.mul b₃ d₂)) kp)
    rw [mul_comm_m hRCA d₃ d₂]
    exact lt_of_mul_lt_mul_right_m hRCA (lt_of_add_lt_add_right_m hRCA hfinal)

end RationalsAndReals

section FormulaCombinators

variable {M : L2Structure}

private def bexLe (v : ℕ) (bound : Term) (φ : Formula) : Formula :=
  .bexN v (.add bound .one) φ

private lemma eval_bexLe (hRCA : ModelsRCA0 M) (v : ℕ) (bound : Term) (φ : Formula)
    (ν : ℕ → M.N) (σ : ℕ → Set M.N) :
    evalFormula M ν σ (bexLe v bound φ) ↔
      ∃ a : M.N, M.le a (evalTerm M ν bound) ∧ evalFormula M (Function.update ν v a) σ φ := by
  simp only [bexLe, evalFormula, evalTerm, lt_succ_iff_le hRCA]

/-- `Δ⁰₀` formula expressing `RatLt M (ν vq₁) (ν vq₂)` (when `strict = true`) or
`RatLe M (ν vq₁) (ν vq₂)` (when `strict = false`), using fresh bound variables `base .. base+7`. -/
private def fRatCmp (strict : Bool) (vq₁ vq₂ base : ℕ) : Formula :=
  let a₁ := base; let p₁ := base + 1; let b₁ := base + 2; let c₁ := base + 3
  let a₂ := base + 4; let p₂ := base + 5; let b₂ := base + 6; let c₂ := base + 7
  let d₁ := Term.add (.var c₁) .one
  let d₂ := Term.add (.var c₂) .one
  let L := Term.add (.mul (.var a₁) d₂) (.mul (.var b₂) d₁)
  let R := Term.add (.mul (.var a₂) d₁) (.mul (.var b₁) d₂)
  bexLe a₁ (.var vq₁) (bexLe p₁ (.var vq₁)
    (.and (fPair (.var a₁) (.var p₁) (.var vq₁))
      (bexLe b₁ (.var p₁) (bexLe c₁ (.var p₁)
        (.and (fPair (.var b₁) (.var c₁) (.var p₁))
          (bexLe a₂ (.var vq₂) (bexLe p₂ (.var vq₂)
            (.and (fPair (.var a₂) (.var p₂) (.var vq₂))
              (bexLe b₂ (.var p₂) (bexLe c₂ (.var p₂)
                (.and (fPair (.var b₂) (.var c₂) (.var p₂))
                  (if strict then .lt L R else fLe L R))))))))))))

private lemma isDelta00_fRatCmp (strict : Bool) (vq₁ vq₂ base : ℕ) :
    IsDelta00 (fRatCmp strict vq₁ vq₂ base) := by
  cases strict <;> trivial

private lemma eval_fRatCmp_true (hRCA : ModelsRCA0 M) {vq₁ vq₂ base : ℕ}
    (h1 : vq₁ < base) (h2 : vq₂ < base) (ν : ℕ → M.N) (σ : ℕ → Set M.N) :
    evalFormula M ν σ (fRatCmp true vq₁ vq₂ base) ↔ RatLt M (ν vq₁) (ν vq₂) := by
  simp only [fRatCmp, eval_bexLe hRCA, evalFormula, evalTerm, fPair, tTwo, ↓reduceIte]
  have hne : ∀ {u w : ℕ}, u ≠ w → ∀ (f : ℕ → M.N) (a : M.N), Function.update f w a u = f u :=
    fun h f a => Function.update_of_ne h a f
  constructor
  · rintro ⟨a₁, _, p₁, _, hpq1, b₁, _, c₁, _, hpbc1, a₂, _, p₂, _, hpq2, b₂, _, c₂, _, hpbc2, hlt⟩
    simp only [Function.update_self,
      hne (by omega : vq₁ ≠ base), hne (by omega : vq₁ ≠ base + 1),
      hne (by omega : vq₂ ≠ base), hne (by omega : vq₂ ≠ base + 1),
      hne (by omega : vq₂ ≠ base + 2), hne (by omega : vq₂ ≠ base + 3),
      hne (by omega : vq₂ ≠ base + 4), hne (by omega : vq₂ ≠ base + 5),
      hne (by omega : base ≠ base + 1), hne (by omega : base ≠ base + 2),
      hne (by omega : base ≠ base + 3), hne (by omega : base ≠ base + 4),
      hne (by omega : base ≠ base + 5), hne (by omega : base ≠ base + 6),
      hne (by omega : base ≠ base + 7),
      hne (by omega : base + 1 ≠ base + 2), hne (by omega : base + 1 ≠ base + 3),
      hne (by omega : base + 2 ≠ base + 3), hne (by omega : base + 2 ≠ base + 4),
      hne (by omega : base + 2 ≠ base + 5), hne (by omega : base + 2 ≠ base + 6),
      hne (by omega : base + 2 ≠ base + 7),
      hne (by omega : base + 3 ≠ base + 4), hne (by omega : base + 3 ≠ base + 5),
      hne (by omega : base + 3 ≠ base + 6), hne (by omega : base + 3 ≠ base + 7),
      hne (by omega : base + 4 ≠ base + 5), hne (by omega : base + 4 ≠ base + 6),
      hne (by omega : base + 4 ≠ base + 7),
      hne (by omega : base + 5 ≠ base + 6), hne (by omega : base + 5 ≠ base + 7),
      hne (by omega : base + 6 ≠ base + 7)] at hpq1 hpbc1 hpq2 hpbc2 hlt
    exact ⟨a₁, b₁, c₁, a₂, b₂, c₂, ⟨p₁, hpbc1, hpq1⟩, ⟨p₂, hpbc2, hpq2⟩, hlt⟩
  · rintro ⟨a₁, b₁, c₁, a₂, b₂, c₂, ⟨p₁, hpbc1, hpq1⟩, ⟨p₂, hpbc2, hpq2⟩, hlt⟩
    have hle1 := isPair_le hRCA hpq1
    have hle1' := isPair_le hRCA hpbc1
    have hle2 := isPair_le hRCA hpq2
    have hle2' := isPair_le hRCA hpbc2
    refine ⟨a₁, hle1.1, p₁, ?_, ?_, b₁, ?_, c₁, ?_, ?_, a₂, ?_, p₂, ?_, ?_, b₂, ?_, c₂, ?_, ?_, ?_⟩
    all_goals
      simp only [Function.update_self,
        hne (by omega : vq₁ ≠ base), hne (by omega : vq₁ ≠ base + 1),
        hne (by omega : vq₂ ≠ base), hne (by omega : vq₂ ≠ base + 1),
        hne (by omega : vq₂ ≠ base + 2), hne (by omega : vq₂ ≠ base + 3),
        hne (by omega : vq₂ ≠ base + 4), hne (by omega : vq₂ ≠ base + 5),
        hne (by omega : base ≠ base + 1), hne (by omega : base ≠ base + 2),
        hne (by omega : base ≠ base + 3), hne (by omega : base ≠ base + 4),
        hne (by omega : base ≠ base + 5), hne (by omega : base ≠ base + 6),
        hne (by omega : base ≠ base + 7),
        hne (by omega : base + 1 ≠ base + 2), hne (by omega : base + 1 ≠ base + 3),
        hne (by omega : base + 2 ≠ base + 3), hne (by omega : base + 2 ≠ base + 4),
        hne (by omega : base + 2 ≠ base + 5), hne (by omega : base + 2 ≠ base + 6),
        hne (by omega : base + 2 ≠ base + 7),
        hne (by omega : base + 3 ≠ base + 4), hne (by omega : base + 3 ≠ base + 5),
        hne (by omega : base + 3 ≠ base + 6), hne (by omega : base + 3 ≠ base + 7),
        hne (by omega : base + 4 ≠ base + 5), hne (by omega : base + 4 ≠ base + 6),
        hne (by omega : base + 4 ≠ base + 7),
        hne (by omega : base + 5 ≠ base + 6), hne (by omega : base + 5 ≠ base + 7),
        hne (by omega : base + 6 ≠ base + 7)]
      first | exact hle1.2 | exact hpq1 | exact hle1'.1 | exact hle1'.2 | exact hpbc1 |
              exact hle2.1 | exact hle2.2 | exact hpq2 | exact hle2'.1 | exact hle2'.2 |
              exact hpbc2 | exact hlt

private lemma eval_fRatCmp_false (hRCA : ModelsRCA0 M) {vq₁ vq₂ base : ℕ}
    (h1 : vq₁ < base) (h2 : vq₂ < base) (ν : ℕ → M.N) (σ : ℕ → Set M.N) :
    evalFormula M ν σ (fRatCmp false vq₁ vq₂ base) ↔ RatLe M (ν vq₁) (ν vq₂) := by
  simp only [fRatCmp, eval_bexLe hRCA, evalFormula, evalTerm, fPair, fLe, tTwo, Bool.false_eq_true,
    ↓reduceIte]
  have hne : ∀ {u w : ℕ}, u ≠ w → ∀ (f : ℕ → M.N) (a : M.N), Function.update f w a u = f u :=
    fun h f a => Function.update_of_ne h a f
  constructor
  · rintro ⟨a₁, _, p₁, _, hpq1, b₁, _, c₁, _, hpbc1, a₂, _, p₂, _, hpq2, b₂, _, c₂, _, hpbc2, hle⟩
    simp only [Function.update_self,
      hne (by omega : vq₁ ≠ base), hne (by omega : vq₁ ≠ base + 1),
      hne (by omega : vq₂ ≠ base), hne (by omega : vq₂ ≠ base + 1),
      hne (by omega : vq₂ ≠ base + 2), hne (by omega : vq₂ ≠ base + 3),
      hne (by omega : vq₂ ≠ base + 4), hne (by omega : vq₂ ≠ base + 5),
      hne (by omega : base ≠ base + 1), hne (by omega : base ≠ base + 2),
      hne (by omega : base ≠ base + 3), hne (by omega : base ≠ base + 4),
      hne (by omega : base ≠ base + 5), hne (by omega : base ≠ base + 6),
      hne (by omega : base ≠ base + 7),
      hne (by omega : base + 1 ≠ base + 2), hne (by omega : base + 1 ≠ base + 3),
      hne (by omega : base + 2 ≠ base + 3), hne (by omega : base + 2 ≠ base + 4),
      hne (by omega : base + 2 ≠ base + 5), hne (by omega : base + 2 ≠ base + 6),
      hne (by omega : base + 2 ≠ base + 7),
      hne (by omega : base + 3 ≠ base + 4), hne (by omega : base + 3 ≠ base + 5),
      hne (by omega : base + 3 ≠ base + 6), hne (by omega : base + 3 ≠ base + 7),
      hne (by omega : base + 4 ≠ base + 5), hne (by omega : base + 4 ≠ base + 6),
      hne (by omega : base + 4 ≠ base + 7),
      hne (by omega : base + 5 ≠ base + 6), hne (by omega : base + 5 ≠ base + 7),
      hne (by omega : base + 6 ≠ base + 7)] at hpq1 hpbc1 hpq2 hpbc2 hle
    exact ⟨a₁, b₁, c₁, a₂, b₂, c₂, ⟨p₁, hpbc1, hpq1⟩, ⟨p₂, hpbc2, hpq2⟩, hle⟩
  · rintro ⟨a₁, b₁, c₁, a₂, b₂, c₂, ⟨p₁, hpbc1, hpq1⟩, ⟨p₂, hpbc2, hpq2⟩, hle⟩
    have hle1 := isPair_le hRCA hpq1
    have hle1' := isPair_le hRCA hpbc1
    have hle2 := isPair_le hRCA hpq2
    have hle2' := isPair_le hRCA hpbc2
    refine ⟨a₁, hle1.1, p₁, ?_, ?_, b₁, ?_, c₁, ?_, ?_, a₂, ?_, p₂, ?_, ?_, b₂, ?_, c₂, ?_, ?_, ?_⟩
    all_goals
      simp only [Function.update_self,
        hne (by omega : vq₁ ≠ base), hne (by omega : vq₁ ≠ base + 1),
        hne (by omega : vq₂ ≠ base), hne (by omega : vq₂ ≠ base + 1),
        hne (by omega : vq₂ ≠ base + 2), hne (by omega : vq₂ ≠ base + 3),
        hne (by omega : vq₂ ≠ base + 4), hne (by omega : vq₂ ≠ base + 5),
        hne (by omega : base ≠ base + 1), hne (by omega : base ≠ base + 2),
        hne (by omega : base ≠ base + 3), hne (by omega : base ≠ base + 4),
        hne (by omega : base ≠ base + 5), hne (by omega : base ≠ base + 6),
        hne (by omega : base ≠ base + 7),
        hne (by omega : base + 1 ≠ base + 2), hne (by omega : base + 1 ≠ base + 3),
        hne (by omega : base + 2 ≠ base + 3), hne (by omega : base + 2 ≠ base + 4),
        hne (by omega : base + 2 ≠ base + 5), hne (by omega : base + 2 ≠ base + 6),
        hne (by omega : base + 2 ≠ base + 7),
        hne (by omega : base + 3 ≠ base + 4), hne (by omega : base + 3 ≠ base + 5),
        hne (by omega : base + 3 ≠ base + 6), hne (by omega : base + 3 ≠ base + 7),
        hne (by omega : base + 4 ≠ base + 5), hne (by omega : base + 4 ≠ base + 6),
        hne (by omega : base + 4 ≠ base + 7),
        hne (by omega : base + 5 ≠ base + 6), hne (by omega : base + 5 ≠ base + 7),
        hne (by omega : base + 6 ≠ base + 7)]
      first | exact hle1.2 | exact hpq1 | exact hle1'.1 | exact hle1'.2 | exact hpbc1 |
              exact hle2.1 | exact hle2.2 | exact hpq2 | exact hle2'.1 | exact hle2'.2 |
              exact hpbc2 | exact hle

/-- `Δ⁰₀` formula expressing `RatAddInvLt M (ν vq₁) (ν vk) (ν vq₂)` using `base .. base+7`. -/
private def fRatAddInvLt (vq₁ vk vq₂ base : ℕ) : Formula :=
  let a₁ := base; let p₁ := base + 1; let b₁ := base + 2; let c₁ := base + 3
  let a₂ := base + 4; let p₂ := base + 5; let b₂ := base + 6; let c₂ := base + 7
  let d₁ := Term.add (.var c₁) .one
  let d₂ := Term.add (.var c₂) .one
  let L := Term.add (.mul (.var a₁) d₂) (.mul (.var b₂) d₁)
  let R := Term.add (.mul (.var a₂) d₁) (.mul (.var b₁) d₂)
  let D := Term.mul d₁ d₂
  let kp := Term.add (.var vk) .one
  bexLe a₁ (.var vq₁) (bexLe p₁ (.var vq₁)
    (.and (fPair (.var a₁) (.var p₁) (.var vq₁))
      (bexLe b₁ (.var p₁) (bexLe c₁ (.var p₁)
        (.and (fPair (.var b₁) (.var c₁) (.var p₁))
          (bexLe a₂ (.var vq₂) (bexLe p₂ (.var vq₂)
            (.and (fPair (.var a₂) (.var p₂) (.var vq₂))
              (bexLe b₂ (.var p₂) (bexLe c₂ (.var p₂)
                (.and (fPair (.var b₂) (.var c₂) (.var p₂))
                  (.lt (.add (.mul L kp) D) (.mul R kp)))))))))))))

private lemma isDelta00_fRatAddInvLt (vq₁ vk vq₂ base : ℕ) :
    IsDelta00 (fRatAddInvLt vq₁ vk vq₂ base) := by
  simp only [fRatAddInvLt, bexLe, IsDelta00, fPair, and_self]

private lemma eval_fRatAddInvLt (hRCA : ModelsRCA0 M) {vq₁ vk vq₂ base : ℕ}
    (h1 : vq₁ < base) (hk : vk < base) (h2 : vq₂ < base) (ν : ℕ → M.N) (σ : ℕ → Set M.N) :
    evalFormula M ν σ (fRatAddInvLt vq₁ vk vq₂ base) ↔ RatAddInvLt M (ν vq₁) (ν vk) (ν vq₂) := by
  simp only [fRatAddInvLt, eval_bexLe hRCA, evalFormula, evalTerm, fPair, tTwo]
  have hne : ∀ {u w : ℕ}, u ≠ w → ∀ (f : ℕ → M.N) (a : M.N), Function.update f w a u = f u :=
    fun h f a => Function.update_of_ne h a f
  constructor
  · rintro ⟨a₁, _, p₁, _, hpq1, b₁, _, c₁, _, hpbc1, a₂, _, p₂, _, hpq2, b₂, _, c₂, _, hpbc2, hlt⟩
    simp only [Function.update_self,
      hne (by omega : vq₁ ≠ base), hne (by omega : vq₁ ≠ base + 1),
      hne (by omega : vq₂ ≠ base), hne (by omega : vq₂ ≠ base + 1),
      hne (by omega : vq₂ ≠ base + 2), hne (by omega : vq₂ ≠ base + 3),
      hne (by omega : vq₂ ≠ base + 4), hne (by omega : vq₂ ≠ base + 5),
      hne (by omega : vk ≠ base), hne (by omega : vk ≠ base + 1),
      hne (by omega : vk ≠ base + 2), hne (by omega : vk ≠ base + 3),
      hne (by omega : vk ≠ base + 4), hne (by omega : vk ≠ base + 5),
      hne (by omega : vk ≠ base + 6), hne (by omega : vk ≠ base + 7),
      hne (by omega : base ≠ base + 1), hne (by omega : base ≠ base + 2),
      hne (by omega : base ≠ base + 3), hne (by omega : base ≠ base + 4),
      hne (by omega : base ≠ base + 5), hne (by omega : base ≠ base + 6),
      hne (by omega : base ≠ base + 7),
      hne (by omega : base + 1 ≠ base + 2), hne (by omega : base + 1 ≠ base + 3),
      hne (by omega : base + 2 ≠ base + 3), hne (by omega : base + 2 ≠ base + 4),
      hne (by omega : base + 2 ≠ base + 5), hne (by omega : base + 2 ≠ base + 6),
      hne (by omega : base + 2 ≠ base + 7),
      hne (by omega : base + 3 ≠ base + 4), hne (by omega : base + 3 ≠ base + 5),
      hne (by omega : base + 3 ≠ base + 6), hne (by omega : base + 3 ≠ base + 7),
      hne (by omega : base + 4 ≠ base + 5), hne (by omega : base + 4 ≠ base + 6),
      hne (by omega : base + 4 ≠ base + 7),
      hne (by omega : base + 5 ≠ base + 6), hne (by omega : base + 5 ≠ base + 7),
      hne (by omega : base + 6 ≠ base + 7)] at hpq1 hpbc1 hpq2 hpbc2 hlt
    exact ⟨a₁, b₁, c₁, a₂, b₂, c₂, ⟨p₁, hpbc1, hpq1⟩, ⟨p₂, hpbc2, hpq2⟩, hlt⟩
  · rintro ⟨a₁, b₁, c₁, a₂, b₂, c₂, ⟨p₁, hpbc1, hpq1⟩, ⟨p₂, hpbc2, hpq2⟩, hlt⟩
    have hle1 := isPair_le hRCA hpq1
    have hle1' := isPair_le hRCA hpbc1
    have hle2 := isPair_le hRCA hpq2
    have hle2' := isPair_le hRCA hpbc2
    refine ⟨a₁, hle1.1, p₁, ?_, ?_, b₁, ?_, c₁, ?_, ?_, a₂, ?_, p₂, ?_, ?_, b₂, ?_, c₂, ?_, ?_, ?_⟩
    all_goals
      simp only [Function.update_self,
        hne (by omega : vq₁ ≠ base), hne (by omega : vq₁ ≠ base + 1),
        hne (by omega : vq₂ ≠ base), hne (by omega : vq₂ ≠ base + 1),
        hne (by omega : vq₂ ≠ base + 2), hne (by omega : vq₂ ≠ base + 3),
        hne (by omega : vq₂ ≠ base + 4), hne (by omega : vq₂ ≠ base + 5),
        hne (by omega : vk ≠ base), hne (by omega : vk ≠ base + 1),
        hne (by omega : vk ≠ base + 2), hne (by omega : vk ≠ base + 3),
        hne (by omega : vk ≠ base + 4), hne (by omega : vk ≠ base + 5),
        hne (by omega : vk ≠ base + 6), hne (by omega : vk ≠ base + 7),
        hne (by omega : base ≠ base + 1), hne (by omega : base ≠ base + 2),
        hne (by omega : base ≠ base + 3), hne (by omega : base ≠ base + 4),
        hne (by omega : base ≠ base + 5), hne (by omega : base ≠ base + 6),
        hne (by omega : base ≠ base + 7),
        hne (by omega : base + 1 ≠ base + 2), hne (by omega : base + 1 ≠ base + 3),
        hne (by omega : base + 2 ≠ base + 3), hne (by omega : base + 2 ≠ base + 4),
        hne (by omega : base + 2 ≠ base + 5), hne (by omega : base + 2 ≠ base + 6),
        hne (by omega : base + 2 ≠ base + 7),
        hne (by omega : base + 3 ≠ base + 4), hne (by omega : base + 3 ≠ base + 5),
        hne (by omega : base + 3 ≠ base + 6), hne (by omega : base + 3 ≠ base + 7),
        hne (by omega : base + 4 ≠ base + 5), hne (by omega : base + 4 ≠ base + 6),
        hne (by omega : base + 4 ≠ base + 7),
        hne (by omega : base + 5 ≠ base + 6), hne (by omega : base + 5 ≠ base + 7),
        hne (by omega : base + 6 ≠ base + 7)]
      first | exact hle1.2 | exact hpq1 | exact hle1'.1 | exact hle1'.2 | exact hpbc1 |
              exact hle2.1 | exact hle2.2 | exact hpq2 | exact hle2'.1 | exact hle2'.2 |
              exact hpbc2 | exact hlt

/-- `Δ⁰₀` formula expressing `pairM (ν vi) (pairM (ν vj) (ν vr)) ∈ σ vX`, using `base, base+1`. -/
private def fMem3 (vi vj vr vX base : ℕ) : Formula :=
  .bexN base (tPairBound (.var vj) (.var vr))
    (.and (fPair (.var vj) (.var vr) (.var base))
      (.bexN (base + 1) (tPairBound (.var vi) (.var base))
        (.and (fPair (.var vi) (.var base) (.var (base + 1)))
          (.mem (.var (base + 1)) vX))))

private lemma isDelta00_fMem3 (vi vj vr vX base : ℕ) :
    IsDelta00 (fMem3 vi vj vr vX base) := by
  simp only [fMem3, IsDelta00, fPair, and_self]

private lemma eval_fMem3 (hRCA : ModelsRCA0 M) {vi vj vr vX base : ℕ}
    (hi : vi < base) (hj : vj < base) (hr : vr < base) (ν : ℕ → M.N) (σ : ℕ → Set M.N) :
    evalFormula M ν σ (fMem3 vi vj vr vX base) ↔
      pairM hRCA (ν vi) (pairM hRCA (ν vj) (ν vr)) ∈ σ vX := by
  simp only [fMem3, evalFormula, evalTerm, fPair, tTwo, tPairBound]
  have hne : ∀ {u w : ℕ}, u ≠ w → ∀ (f : ℕ → M.N) (a : M.N), Function.update f w a u = f u :=
    fun h f a => Function.update_of_ne h a f
  constructor
  · rintro ⟨t₁, _, hp1, t₂, _, hp2, hmem⟩
    simp only [Function.update_self,
      hne (by omega : vi ≠ base), hne (by omega : vi ≠ base + 1),
      hne (by omega : vj ≠ base), hne (by omega : vr ≠ base),
      hne (by omega : base ≠ base + 1)] at hp1 hp2 hmem
    have ht1 : t₁ = pairM hRCA (ν vj) (ν vr) := (isPair_iff_eq_pairM hRCA _ _ _).mp hp1
    subst ht1
    have ht2 : t₂ = pairM hRCA (ν vi) (pairM hRCA (ν vj) (ν vr)) :=
      (isPair_iff_eq_pairM hRCA _ _ _).mp hp2
    rwa [← ht2]
  · intro hmem
    refine ⟨pairM hRCA (ν vj) (ν vr), isPair_lt_bound hRCA (isPair_pairM hRCA _ _), ?_,
      pairM hRCA (ν vi) (pairM hRCA (ν vj) (ν vr)), ?_, ?_, ?_⟩
    all_goals
      simp only [Function.update_self,
        hne (by omega : vi ≠ base), hne (by omega : vi ≠ base + 1),
        hne (by omega : vj ≠ base), hne (by omega : vr ≠ base),
        hne (by omega : base ≠ base + 1)]
      first | exact isPair_pairM hRCA _ _ |
              exact isPair_lt_bound hRCA (isPair_pairM hRCA _ _) | exact hmem

/-- Semantic helper: every prior index `k < t` with `fstM k ≤ n` has an open interval
`r = ⟨a, b⟩ < R` in `X_{fstM k, sndM k}` strictly enclosing `[c, d]`. -/
private def AllPrev (M : L2Structure) (hRCA : ModelsRCA0 M)
    (n : M.N) (X : Set M.N) (t c d R : M.N) : Prop :=
  ∀ k : M.N, M.lt k t → M.le (fstM hRCA k) n →
    ∃ r : M.N, M.lt r R ∧
      pairM hRCA (fstM hRCA k) (pairM hRCA (sndM hRCA k) r) ∈ X ∧
      RatLt M (fstM hRCA r) c ∧ RatLt M d (sndM hRCA r)

/-- `Δ⁰₀` formula expressing `AllPrev M hRCA (ν vn) (σ vX) (ν vt) (ν vc) (ν vd) (ν vR)`. -/
private def fAllPrev (vn vt vc vd vR vX base : ℕ) : Formula :=
  let vk := base; let vi' := base + 1; let vj' := base + 2
  let vr := base + 3; let va := base + 4; let vb := base + 5
  .ballN vk (.var vt)
    (bexLe vi' (.var vk) (bexLe vj' (.var vk)
      (.and (fPair (.var vi') (.var vj') (.var vk))
        (.imp (fLe (.var vi') (.var vn))
          (.bexN vr (.var vR)
            (bexLe va (.var vr) (bexLe vb (.var vr)
              (.and (fPair (.var va) (.var vb) (.var vr))
                (.and (fMem3 vi' vj' vr vX (base + 6))
                  (.and (fRatCmp true va vc (base + 6))
                    (fRatCmp true vd vb (base + 6))))))))))))

private lemma isDelta00_fAllPrev (vn vt vc vd vR vX base : ℕ) :
    IsDelta00 (fAllPrev vn vt vc vd vR vX base) := by
  simp only [fAllPrev, bexLe, IsDelta00, fPair, fLe,
    isDelta00_fMem3, isDelta00_fRatCmp, and_self]

private lemma eval_fAllPrev (hRCA : ModelsRCA0 M) {vn vt vc vd vR vX base : ℕ}
    (hn : vn < base) (_ht : vt < base) (hc : vc < base) (hd : vd < base) (hR : vR < base)
    (ν : ℕ → M.N) (σ : ℕ → Set M.N) :
    evalFormula M ν σ (fAllPrev vn vt vc vd vR vX base) ↔
      AllPrev M hRCA (ν vn) (σ vX) (ν vt) (ν vc) (ν vd) (ν vR) := by
  have hne : ∀ {u w : ℕ}, u ≠ w → ∀ (f : ℕ → M.N) (a : M.N), Function.update f w a u = f u :=
    fun h f a => Function.update_of_ne h a f
  unfold fAllPrev AllPrev
  simp only [eval_bexLe hRCA, evalFormula, evalTerm, fPair, fLe, tTwo]
  constructor
  · intro h k hkt hik
    rcases h k hkt with ⟨i', _, j', _, hpk, himp⟩
    simp only [Function.update_self,
      hne (by omega : base ≠ base + 1), hne (by omega : base ≠ base + 2),
      hne (by omega : base + 1 ≠ base + 2),
      hne (by omega : vn ≠ base), hne (by omega : vn ≠ base + 1), hne (by omega : vn ≠ base + 2),
      hne (by omega : vR ≠ base), hne (by omega : vR ≠ base + 1), hne (by omega : vR ≠ base + 2)]
      at hpk himp
    have ⟨hi', hj'⟩ := isPair_inj hRCA hpk (isPair_fstM_sndM hRCA k)
    subst hi'; subst hj'
    rcases himp hik with ⟨r, hrR, a, _, b, _, hpr, hmem, hlt1, hlt2⟩
    rw [eval_fMem3 hRCA (by omega) (by omega) (by omega)] at hmem
    rw [eval_fRatCmp_true hRCA (by omega) (by omega)] at hlt1 hlt2
    simp only [Function.update_self,
      hne (by omega : base + 1 ≠ base + 2),
      hne (by omega : base + 1 ≠ base + 3), hne (by omega : base + 1 ≠ base + 4),
      hne (by omega : base + 1 ≠ base + 5),
      hne (by omega : base + 2 ≠ base + 3), hne (by omega : base + 2 ≠ base + 4),
      hne (by omega : base + 2 ≠ base + 5),
      hne (by omega : base + 3 ≠ base + 4), hne (by omega : base + 3 ≠ base + 5),
      hne (by omega : base + 4 ≠ base + 5),
      hne (by omega : vc ≠ base), hne (by omega : vc ≠ base + 1), hne (by omega : vc ≠ base + 2),
      hne (by omega : vc ≠ base + 3), hne (by omega : vc ≠ base + 4), hne (by omega : vc ≠ base + 5),
      hne (by omega : vd ≠ base), hne (by omega : vd ≠ base + 1), hne (by omega : vd ≠ base + 2),
      hne (by omega : vd ≠ base + 3), hne (by omega : vd ≠ base + 4), hne (by omega : vd ≠ base + 5)]
      at hpr hmem hlt1 hlt2
    have ⟨ha, hb⟩ := isPair_inj hRCA hpr (isPair_fstM_sndM hRCA r)
    subst ha; subst hb
    exact ⟨r, hrR, hmem, hlt1, hlt2⟩
  · intro h k hkt
    have hk_le := isPair_le hRCA (isPair_fstM_sndM hRCA k)
    refine ⟨fstM hRCA k, ?_, sndM hRCA k, ?_, ?_, ?_⟩
    · simp only [Function.update_self]; exact hk_le.1
    · simp only [Function.update_self, hne (by omega : base ≠ base + 1)]; exact hk_le.2
    · simp only [Function.update_self,
        hne (by omega : base ≠ base + 1), hne (by omega : base ≠ base + 2),
        hne (by omega : base + 1 ≠ base + 2)]
      exact isPair_fstM_sndM hRCA k
    · intro hik
      simp only [Function.update_self,
        hne (by omega : base + 1 ≠ base + 2),
        hne (by omega : vn ≠ base), hne (by omega : vn ≠ base + 1), hne (by omega : vn ≠ base + 2)]
        at hik
      rcases h k hkt hik with ⟨r, hrR, hmem, hlt1, hlt2⟩
      have hr_le := isPair_le hRCA (isPair_fstM_sndM hRCA r)
      refine ⟨r, ?_, fstM hRCA r, ?_, sndM hRCA r, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hne (by omega : vR ≠ base), hne (by omega : vR ≠ base + 1),
          hne (by omega : vR ≠ base + 2)]
        exact hrR
      · simp only [Function.update_self]; exact hr_le.1
      · simp only [Function.update_self, hne (by omega : base + 3 ≠ base + 4)]; exact hr_le.2
      · simp only [Function.update_self,
          hne (by omega : base + 3 ≠ base + 4), hne (by omega : base + 3 ≠ base + 5),
          hne (by omega : base + 4 ≠ base + 5)]
        exact isPair_fstM_sndM hRCA r
      · rw [eval_fMem3 hRCA (by omega) (by omega) (by omega)]
        simp only [Function.update_self,
          hne (by omega : base + 1 ≠ base + 2), hne (by omega : base + 1 ≠ base + 3),
          hne (by omega : base + 1 ≠ base + 4), hne (by omega : base + 1 ≠ base + 5),
          hne (by omega : base + 2 ≠ base + 3), hne (by omega : base + 2 ≠ base + 4),
          hne (by omega : base + 2 ≠ base + 5),
          hne (by omega : base + 3 ≠ base + 4), hne (by omega : base + 3 ≠ base + 5)]
        exact hmem
      · rw [eval_fRatCmp_true hRCA (by omega) (by omega)]
        simp only [Function.update_self,
          hne (by omega : base + 4 ≠ base + 5),
          hne (by omega : vc ≠ base), hne (by omega : vc ≠ base + 1), hne (by omega : vc ≠ base + 2),
          hne (by omega : vc ≠ base + 3), hne (by omega : vc ≠ base + 4), hne (by omega : vc ≠ base + 5)]
        exact hlt1
      · rw [eval_fRatCmp_true hRCA (by omega) (by omega)]
        simp only [Function.update_self,
          hne (by omega : vd ≠ base), hne (by omega : vd ≠ base + 1), hne (by omega : vd ≠ base + 2),
          hne (by omega : vd ≠ base + 3), hne (by omega : vd ≠ base + 4), hne (by omega : vd ≠ base + 5)]
        exact hlt2

/-- The disjointness condition `Psi` for the `(i, j)`-th closed set and rational box `[c, d]`
with witness bound `R`. -/
private def Psi (M : L2Structure) (hRCA : ModelsRCA0 M) (n : M.N) (X : Set M.N)
    (i j c d R : M.N) : Prop :=
  RatLt M c d ∧ AllPrev M hRCA n X (pairM hRCA i j) c d R

private def fPsi (vn vi vj vc vd vR vX base : ℕ) : Formula :=
  .and (fRatCmp true vc vd base)
    (.bexN base (tPairBound (.var vi) (.var vj))
      (.and (fPair (.var vi) (.var vj) (.var base))
        (fAllPrev vn base vc vd vR vX (base + 1))))

private lemma isDelta00_fPsi (vn vi vj vc vd vR vX base : ℕ) :
    IsDelta00 (fPsi vn vi vj vc vd vR vX base) := by
  exact ⟨isDelta00_fRatCmp true vc vd base, trivial, isDelta00_fAllPrev vn base vc vd vR vX (base + 1)⟩

private lemma eval_fPsi (hRCA : ModelsRCA0 M) {vn vi vj vc vd vR vX base : ℕ}
    (hn : vn < base) (hi : vi < base) (hj : vj < base)
    (hc : vc < base) (hd : vd < base) (hR : vR < base)
    (ν : ℕ → M.N) (σ : ℕ → Set M.N) :
    evalFormula M ν σ (fPsi vn vi vj vc vd vR vX base) ↔
      Psi M hRCA (ν vn) (σ vX) (ν vi) (ν vj) (ν vc) (ν vd) (ν vR) := by
  have hne : ∀ {u w : ℕ}, u ≠ w → ∀ (f : ℕ → M.N) (a : M.N), Function.update f w a u = f u :=
    fun h f a => Function.update_of_ne h a f
  unfold fPsi Psi
  simp only [evalFormula, evalTerm, fPair, tTwo, tPairBound,
    eval_fRatCmp_true hRCA hc hd]
  constructor
  · rintro ⟨hcd, p, _, hpij, hall⟩
    rw [eval_fAllPrev hRCA (by omega) (by omega) (by omega) (by omega) (by omega)] at hall
    simp only [Function.update_self,
      hne (by omega : vn ≠ base), hne (by omega : vi ≠ base), hne (by omega : vj ≠ base),
      hne (by omega : vc ≠ base), hne (by omega : vd ≠ base), hne (by omega : vR ≠ base)]
      at hpij hall
    have hp : p = pairM hRCA (ν vi) (ν vj) := (isPair_iff_eq_pairM hRCA _ _ _).mp hpij
    subst hp
    exact ⟨hcd, hall⟩
  · rintro ⟨hcd, hall⟩
    refine ⟨hcd, pairM hRCA (ν vi) (ν vj), isPair_lt_bound hRCA (isPair_pairM hRCA _ _), ?_, ?_⟩
    · simp only [Function.update_self,
        hne (by omega : vi ≠ base), hne (by omega : vj ≠ base)]
      exact isPair_pairM hRCA _ _
    · rw [eval_fAllPrev hRCA (by omega) (by omega) (by omega) (by omega) (by omega)]
      simp only [Function.update_self,
        hne (by omega : vn ≠ base), hne (by omega : vc ≠ base),
        hne (by omega : vd ≠ base), hne (by omega : vR ≠ base)]
      exact hall

/-- `Δ⁰₀` comprehension formula defining the refined `F_σ`-cover `Y` (with `w = var 0`,
`n = var 1`, `X = svar 0`). -/
private def fY : Formula :=
  bexLe 2 (.var 0) (bexLe 3 (.var 0)
    (.and (fPair (.var 2) (.var 3) (.var 0))
      (bexLe 4 (.var 3) (bexLe 5 (.var 3)
        (.and (fPair (.var 4) (.var 5) (.var 3))
          (bexLe 6 (.var 4) (bexLe 7 (.var 4)
            (.and (fPair (.var 6) (.var 7) (.var 4))
              (bexLe 8 (.var 7) (bexLe 9 (.var 7)
                (.and (fPair (.var 8) (.var 9) (.var 7))
                  (bexLe 10 (.var 9) (bexLe 11 (.var 9)
                    (.and (fPair (.var 10) (.var 11) (.var 9))
                      (bexLe 12 (.var 5) (bexLe 13 (.var 5)
                        (.and (fPair (.var 12) (.var 13) (.var 5))
                          (.or (.not (fPsi 1 2 6 8 10 11 0 14))
                            (.or (fMem3 2 6 5 0 14)
                              (.or (fRatCmp false 13 8 14)
                                (fRatCmp false 10 12 14)))))))))))))))))))))

private lemma isDelta00_fY : IsDelta00 fY := by
  simp only [fY, bexLe, IsDelta00, fPair, isDelta00_fPsi, isDelta00_fMem3, isDelta00_fRatCmp,
    and_self]

/-- `Σ⁰₁` induction formula for proving that `⋃_{i ≤ n} Y_i` covers `ℝ_M`
(with `t = var 0`, `n = var 1`, `X = svar 0`, `x = svar 1`). -/
private def fCov : Formula :=
  .exN 2 (.exN 3 (.exN 4 (.exN 5 (.exN 6 (.exN 7 (.exN 8 (.exN 9 (.exN 10
    (.and (fPair (.var 5) (.var 6) (.var 7))
      (.and (.mem (.var 7) 1)
        (.and (fRatAddInvLt 2 5 6 11)
          (.and (fPair (.var 8) (.var 9) (.var 10))
            (.and (.mem (.var 10) 1)
              (.and (fRatAddInvLt 9 8 3 11)
                (fAllPrev 1 0 2 3 4 0 11)))))))))))))))

private lemma isSigma01_fCov : IsSigma01 fCov := by
  simp only [fCov, IsSigma01, IsDelta00, fPair,
    isDelta00_fRatAddInvLt, isDelta00_fAllPrev, and_self]

end FormulaCombinators

section MainProof

variable {M : L2Structure}

private lemma mem_slice_slice_iff (hRCA : ModelsRCA0 M) (F : Set M.N) (i m u v : M.N) :
    PairIn M u v (Slice M (Slice M F i) m) ↔
      pairM hRCA i (pairM hRCA m (pairM hRCA u v)) ∈ F := by
  simp only [Slice, Set.mem_ofPred_eq, pairIn_iff hRCA]

private lemma rca0_proves_covering_reduction (hRCA : ModelsRCA0 M) :
    FSigmaCoverReduction M := by
  intro n X hX hCover
  let νY : ℕ → M.N := fun i => if i = 1 then n else M.zero
  let σY : ℕ → Set M.N := fun _ => X
  let Y : Set M.N := {w : M.N | evalFormula M (Function.update νY 0 w) σY fY}
  have hY_mem : Y ∈ M.S := delta00_ca hRCA fY 0 νY σY (fun _ => hX) isDelta00_fY
  have hY_char : ∀ i j c d R u v : M.N,
      let l := pairM hRCA c (pairM hRCA d R)
      let m := pairM hRCA j l
      let r := pairM hRCA u v
      pairM hRCA i (pairM hRCA m r) ∈ Y ↔
        (¬ Psi M hRCA n X i j c d R ∨
         pairM hRCA i (pairM hRCA j r) ∈ X ∨
         RatLe M v c ∨ RatLe M d u) := by
    intro i j c d R u v l m r
    have hne : ∀ {a b : ℕ}, a ≠ b → ∀ (f : ℕ → M.N) (z : M.N), Function.update f b z a = f a :=
      fun h f z => Function.update_of_ne h z f
    change evalFormula M (Function.update νY 0 (pairM hRCA i (pairM hRCA m r))) σY fY ↔ _
    unfold fY
    simp only [eval_bexLe hRCA, evalFormula, evalTerm, fPair, tTwo]
    constructor
    · rintro ⟨i', _, s1', _, hp0, m', _, r', _, hp3, j', _, l', _, hp4,
        c', _, l1', _, hp7, d', _, R', _, hp9, u', _, v', _, hp5, hbody⟩
      rw [eval_fPsi hRCA (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          eval_fMem3 hRCA (by omega) (by omega) (by omega),
          eval_fRatCmp_false hRCA (by omega) (by omega),
          eval_fRatCmp_false hRCA (by omega) (by omega)] at hbody
      simp only [Function.update_self,
        hne (by omega : 0 ≠ 2), hne (by omega : 0 ≠ 3),
        hne (by omega : 1 ≠ 0), hne (by omega : 1 ≠ 2), hne (by omega : 1 ≠ 3),
        hne (by omega : 1 ≠ 4), hne (by omega : 1 ≠ 5), hne (by omega : 1 ≠ 6),
        hne (by omega : 1 ≠ 7), hne (by omega : 1 ≠ 8), hne (by omega : 1 ≠ 9),
        hne (by omega : 1 ≠ 10), hne (by omega : 1 ≠ 11), hne (by omega : 1 ≠ 12),
        hne (by omega : 1 ≠ 13),
        hne (by omega : 2 ≠ 3), hne (by omega : 2 ≠ 4), hne (by omega : 2 ≠ 5),
        hne (by omega : 2 ≠ 6), hne (by omega : 2 ≠ 7), hne (by omega : 2 ≠ 8),
        hne (by omega : 2 ≠ 9), hne (by omega : 2 ≠ 10), hne (by omega : 2 ≠ 11),
        hne (by omega : 2 ≠ 12), hne (by omega : 2 ≠ 13),
        hne (by omega : 3 ≠ 4), hne (by omega : 3 ≠ 5),
        hne (by omega : 4 ≠ 5), hne (by omega : 4 ≠ 6), hne (by omega : 4 ≠ 7),
        hne (by omega : 5 ≠ 6), hne (by omega : 5 ≠ 7), hne (by omega : 5 ≠ 8),
        hne (by omega : 5 ≠ 9), hne (by omega : 5 ≠ 10), hne (by omega : 5 ≠ 11),
        hne (by omega : 5 ≠ 12), hne (by omega : 5 ≠ 13),
        hne (by omega : 6 ≠ 7), hne (by omega : 6 ≠ 8), hne (by omega : 6 ≠ 9),
        hne (by omega : 6 ≠ 10), hne (by omega : 6 ≠ 11), hne (by omega : 6 ≠ 12),
        hne (by omega : 6 ≠ 13),
        hne (by omega : 7 ≠ 8), hne (by omega : 7 ≠ 9),
        hne (by omega : 8 ≠ 9), hne (by omega : 8 ≠ 10), hne (by omega : 8 ≠ 11),
        hne (by omega : 8 ≠ 12), hne (by omega : 8 ≠ 13),
        hne (by omega : 9 ≠ 10), hne (by omega : 9 ≠ 11),
        hne (by omega : 10 ≠ 11), hne (by omega : 10 ≠ 12), hne (by omega : 10 ≠ 13),
        hne (by omega : 11 ≠ 12), hne (by omega : 11 ≠ 13),
        hne (by omega : 12 ≠ 13), νY, σY, ↓reduceIte] at hp0 hp3 hp4 hp7 hp9 hp5 hbody
      have ⟨hi', hs1'⟩ := isPair_inj hRCA hp0 (isPair_pairM hRCA i (pairM hRCA m r))
      subst hi'; subst hs1'
      have ⟨hm', hr'⟩ := isPair_inj hRCA hp3 (isPair_pairM hRCA m r)
      subst hm'; subst hr'
      have ⟨hj', hl'⟩ := isPair_inj hRCA hp4 (isPair_pairM hRCA j l)
      subst hj'; subst hl'
      have ⟨hc', hl1'⟩ := isPair_inj hRCA hp7 (isPair_pairM hRCA c (pairM hRCA d R))
      subst hc'; subst hl1'
      have ⟨hd', hR'⟩ := isPair_inj hRCA hp9 (isPair_pairM hRCA d R)
      subst hd'; subst hR'
      have ⟨hu', hv'⟩ := isPair_inj hRCA hp5 (isPair_pairM hRCA u v)
      subst hu'; subst hv'
      exact hbody
    · intro hbody
      let s1 := pairM hRCA m r
      let l1 := pairM hRCA d R
      have hle0 := isPair_le hRCA (isPair_pairM hRCA i s1)
      have hle3 := isPair_le hRCA (isPair_pairM hRCA m r)
      have hle4 := isPair_le hRCA (isPair_pairM hRCA j l)
      have hle7 := isPair_le hRCA (isPair_pairM hRCA c l1)
      have hle9 := isPair_le hRCA (isPair_pairM hRCA d R)
      have hle5 := isPair_le hRCA (isPair_pairM hRCA u v)
      refine ⟨i, ?_, s1, ?_, ?_, m, ?_, r, ?_, ?_, j, ?_, l, ?_, ?_,
        c, ?_, l1, ?_, ?_, d, ?_, R, ?_, ?_, u, ?_, v, ?_, ?_, ?_⟩
      all_goals
        try rw [eval_fPsi hRCA (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        try rw [eval_fMem3 hRCA (by omega) (by omega) (by omega)]
        try rw [eval_fRatCmp_false hRCA (by omega) (by omega)]
        try rw [eval_fRatCmp_false hRCA (by omega) (by omega)]
        simp only [Function.update_self,
          hne (by omega : 0 ≠ 2), hne (by omega : 0 ≠ 3),
          hne (by omega : 1 ≠ 0), hne (by omega : 1 ≠ 2), hne (by omega : 1 ≠ 3),
          hne (by omega : 1 ≠ 4), hne (by omega : 1 ≠ 5), hne (by omega : 1 ≠ 6),
          hne (by omega : 1 ≠ 7), hne (by omega : 1 ≠ 8), hne (by omega : 1 ≠ 9),
          hne (by omega : 1 ≠ 10), hne (by omega : 1 ≠ 11), hne (by omega : 1 ≠ 12),
          hne (by omega : 1 ≠ 13),
          hne (by omega : 2 ≠ 3), hne (by omega : 2 ≠ 4), hne (by omega : 2 ≠ 5),
          hne (by omega : 2 ≠ 6), hne (by omega : 2 ≠ 7), hne (by omega : 2 ≠ 8),
          hne (by omega : 2 ≠ 9), hne (by omega : 2 ≠ 10), hne (by omega : 2 ≠ 11),
          hne (by omega : 2 ≠ 12), hne (by omega : 2 ≠ 13),
          hne (by omega : 3 ≠ 4), hne (by omega : 3 ≠ 5),
          hne (by omega : 4 ≠ 5), hne (by omega : 4 ≠ 6), hne (by omega : 4 ≠ 7),
          hne (by omega : 5 ≠ 6), hne (by omega : 5 ≠ 7), hne (by omega : 5 ≠ 8),
          hne (by omega : 5 ≠ 9), hne (by omega : 5 ≠ 10), hne (by omega : 5 ≠ 11),
          hne (by omega : 5 ≠ 12), hne (by omega : 5 ≠ 13),
          hne (by omega : 6 ≠ 7), hne (by omega : 6 ≠ 8), hne (by omega : 6 ≠ 9),
          hne (by omega : 6 ≠ 10), hne (by omega : 6 ≠ 11), hne (by omega : 6 ≠ 12),
          hne (by omega : 6 ≠ 13),
          hne (by omega : 7 ≠ 8), hne (by omega : 7 ≠ 9),
          hne (by omega : 8 ≠ 9), hne (by omega : 8 ≠ 10), hne (by omega : 8 ≠ 11),
          hne (by omega : 8 ≠ 12), hne (by omega : 8 ≠ 13),
          hne (by omega : 9 ≠ 10), hne (by omega : 9 ≠ 11),
          hne (by omega : 10 ≠ 11), hne (by omega : 10 ≠ 12), hne (by omega : 10 ≠ 13),
          hne (by omega : 11 ≠ 12), hne (by omega : 11 ≠ 13),
          hne (by omega : 12 ≠ 13), νY, σY, ↓reduceIte]
        first | exact hle0.1 | exact hle0.2 | exact hle3.1 | exact hle3.2 |
                exact hle4.1 | exact hle4.2 | exact hle7.1 | exact hle7.2 |
                exact hle9.1 | exact hle9.2 | exact hle5.1 | exact hle5.2 |
                exact isPair_pairM hRCA _ _ | exact hbody
  have hY_sub : ∀ i m : M.N, ∀ x : Set M.N,
      InClosed M x (Slice M (Slice M Y i) m) →
      InClosed M x (Slice M (Slice M X i) (fstM hRCA m)) := by
    intro i m x hcl hopen
    apply hcl
    rcases hopen with ⟨u, v, huv, hu, hv⟩
    rw [mem_slice_slice_iff hRCA] at huv
    let j := fstM hRCA m
    let l := sndM hRCA m
    let c := fstM hRCA l
    let d := fstM hRCA (sndM hRCA l)
    let R := sndM hRCA (sndM hRCA l)
    have hl_eq : pairM hRCA c (pairM hRCA d R) = l := by
      simp only [c, d, R, pairM_fstM_sndM hRCA]
    have hm_eq : pairM hRCA j (pairM hRCA c (pairM hRCA d R)) = m := by
      rw [hl_eq]; exact pairM_fstM_sndM hRCA m
    refine ⟨u, v, ?_, hu, hv⟩
    rw [mem_slice_slice_iff hRCA, ← hm_eq]
    exact (hY_char i j c d R u v).mpr (Or.inr (Or.inl huv))
  have hDisj_lt : ∀ i₁ i₂ m₁ m₂ : M.N, M.le i₁ n →
      M.lt (pairM hRCA i₁ (fstM hRCA m₁)) (pairM hRCA i₂ (fstM hRCA m₂)) →
      ∀ x : Set M.N, IsReal M x →
      InClosed M x (Slice M (Slice M Y i₁) m₁) →
      InClosed M x (Slice M (Slice M Y i₂) m₂) → False := by
    intro i₁ i₂ m₁ m₂ hi₁ hlt x hx hcl₁ hcl₂
    have hclX₁ : InClosed M x (Slice M (Slice M X i₁) (fstM hRCA m₁)) := hY_sub i₁ m₁ x hcl₁
    let j₂ := fstM hRCA m₂
    let l₂ := sndM hRCA m₂
    let c₂ := fstM hRCA l₂
    let d₂ := fstM hRCA (sndM hRCA l₂)
    let R₂ := sndM hRCA (sndM hRCA l₂)
    have hl₂_eq : pairM hRCA c₂ (pairM hRCA d₂ R₂) = l₂ := by
      simp only [c₂, d₂, R₂, pairM_fstM_sndM hRCA]
    have hm₂_eq : pairM hRCA j₂ (pairM hRCA c₂ (pairM hRCA d₂ R₂)) = m₂ := by
      rw [hl₂_eq]; exact pairM_fstM_sndM hRCA m₂
    obtain ⟨u₀, v₀, hu₀, hv₀⟩ := exists_rat_bounds hRCA hx
    have hPsi₂ : Psi M hRCA n X i₂ j₂ c₂ d₂ R₂ := by
      by_contra hnot
      apply hcl₂
      refine ⟨u₀, v₀, ?_, hu₀, hv₀⟩
      rw [mem_slice_slice_iff hRCA, ← hm₂_eq]
      exact (hY_char i₂ j₂ c₂ d₂ R₂ u₀ v₀).mpr (Or.inl hnot)
    have hnot_xc₂ : ¬ RealLtRat M x c₂ := by
      intro hxc
      apply hcl₂
      refine ⟨u₀, c₂, ?_, hu₀, hxc⟩
      rw [mem_slice_slice_iff hRCA, ← hm₂_eq]
      exact (hY_char i₂ j₂ c₂ d₂ R₂ u₀ c₂).mpr (Or.inr (Or.inr (Or.inl (ratLe_refl hRCA c₂))))
    have hnot_d₂x : ¬ RatLtReal M d₂ x := by
      intro hdx
      apply hcl₂
      refine ⟨d₂, v₀, ?_, hdx, hv₀⟩
      rw [mem_slice_slice_iff hRCA, ← hm₂_eq]
      exact (hY_char i₂ j₂ c₂ d₂ R₂ d₂ v₀).mpr (Or.inr (Or.inr (Or.inr (ratLe_refl hRCA d₂))))
    have hfst : fstM hRCA (pairM hRCA i₁ (fstM hRCA m₁)) = i₁ := fstM_pairM hRCA _ _
    have hsnd : sndM hRCA (pairM hRCA i₁ (fstM hRCA m₁)) = fstM hRCA m₁ := sndM_pairM hRCA _ _
    rcases hPsi₂.2 (pairM hRCA i₁ (fstM hRCA m₁)) hlt (by rw [hfst]; exact hi₁) with ⟨r, _, hrX, hac, hdb⟩
    rw [hfst, hsnd] at hrX
    have hax : RatLtReal M (fstM hRCA r) x := by
      rcases ratLtReal_or_realLtRat hRCA hx hac with h1 | h2
      · exact h1
      · exact False.elim (hnot_xc₂ h2)
    have hxb : RealLtRat M x (sndM hRCA r) := by
      rcases ratLtReal_or_realLtRat hRCA hx hdb with h1 | h2
      · exact False.elim (hnot_d₂x h1)
      · exact h2
    apply hclX₁
    refine ⟨fstM hRCA r, sndM hRCA r, ?_, hax, hxb⟩
    rw [mem_slice_slice_iff hRCA, pairM_fstM_sndM hRCA]
    exact hrX
  refine ⟨Y, hY_mem, ?_, ?_, ?_⟩
  · intro i₁ i₂ hi₁ hi₂ hne x hx ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
    have hp_ne : pairM hRCA i₁ (fstM hRCA m₁) ≠ pairM hRCA i₂ (fstM hRCA m₂) :=
      fun heq => hne (pairM_inj hRCA heq).1
    rcases lt_trichotomy_m hRCA (pairM hRCA i₁ (fstM hRCA m₁)) (pairM hRCA i₂ (fstM hRCA m₂)) with
      hlt | heq | hgt
    · exact hDisj_lt i₁ i₂ m₁ m₂ hi₁ hlt x hx hm₁ hm₂
    · exact hp_ne heq
    · exact hDisj_lt i₂ i₁ m₂ m₁ hi₂ hgt x hx hm₂ hm₁
  · intro x hx
    by_contra hnot
    have hNotCov : ∀ i : M.N, M.le i n → ¬ InFSigma M x (Slice M Y i) :=
      fun i hi hmem => hnot ⟨i, hi, hmem⟩
    let νC : ℕ → M.N := fun i => if i = 1 then n else M.zero
    let σC : ℕ → Set M.N := fun i => if i = 0 then X else x
    have hσC : ∀ i : ℕ, σC i ∈ M.S := by
      intro i
      by_cases hi : i = 0
      · simp [σC, hi, hX]
      · simp [σC, hi, hx.1]
    have hCov_eval : ∀ t : M.N,
        evalFormula M (Function.update νC 0 t) σC fCov ↔
          ∃ c d R : M.N, RatLtReal M c x ∧ RealLtRat M x d ∧ AllPrev M hRCA n X t c d R := by
      intro t
      have hne : ∀ {a b : ℕ}, a ≠ b → ∀ (f : ℕ → M.N) (z : M.N), Function.update f b z a = f a :=
        fun h f z => Function.update_of_ne h z f
      unfold fCov
      simp only [evalFormula, evalTerm, fPair, tTwo]
      constructor
      · rintro ⟨c, d, R, k₁, r₁, p₁, k₂, r₂, p₂, hp1, hm1, hlt1, hp2, hm2, hlt2, hall⟩
        rw [eval_fRatAddInvLt hRCA (by omega) (by omega) (by omega)] at hlt1 hlt2
        rw [eval_fAllPrev hRCA (by omega) (by omega) (by omega) (by omega) (by omega)] at hall
        simp only [Function.update_self,
          hne (by omega : 0 ≠ 2), hne (by omega : 0 ≠ 3), hne (by omega : 0 ≠ 4),
          hne (by omega : 0 ≠ 5), hne (by omega : 0 ≠ 6), hne (by omega : 0 ≠ 7),
          hne (by omega : 0 ≠ 8), hne (by omega : 0 ≠ 9), hne (by omega : 0 ≠ 10),
          hne (by omega : 1 ≠ 0), hne (by omega : 1 ≠ 2), hne (by omega : 1 ≠ 3),
          hne (by omega : 1 ≠ 4), hne (by omega : 1 ≠ 5), hne (by omega : 1 ≠ 6),
          hne (by omega : 1 ≠ 7), hne (by omega : 1 ≠ 8), hne (by omega : 1 ≠ 9),
          hne (by omega : 1 ≠ 10),
          hne (by omega : 2 ≠ 3), hne (by omega : 2 ≠ 4), hne (by omega : 2 ≠ 5),
          hne (by omega : 2 ≠ 6), hne (by omega : 2 ≠ 7), hne (by omega : 2 ≠ 8),
          hne (by omega : 2 ≠ 9), hne (by omega : 2 ≠ 10),
          hne (by omega : 3 ≠ 4), hne (by omega : 3 ≠ 5), hne (by omega : 3 ≠ 6),
          hne (by omega : 3 ≠ 7), hne (by omega : 3 ≠ 8), hne (by omega : 3 ≠ 9),
          hne (by omega : 3 ≠ 10),
          hne (by omega : 4 ≠ 5), hne (by omega : 4 ≠ 6), hne (by omega : 4 ≠ 7),
          hne (by omega : 4 ≠ 8), hne (by omega : 4 ≠ 9), hne (by omega : 4 ≠ 10),
          hne (by omega : 5 ≠ 6), hne (by omega : 5 ≠ 7), hne (by omega : 5 ≠ 8),
          hne (by omega : 5 ≠ 9), hne (by omega : 5 ≠ 10),
          hne (by omega : 6 ≠ 7), hne (by omega : 6 ≠ 8), hne (by omega : 6 ≠ 9),
          hne (by omega : 6 ≠ 10),
          hne (by omega : 7 ≠ 8), hne (by omega : 7 ≠ 9), hne (by omega : 7 ≠ 10),
          hne (by omega : 8 ≠ 9), hne (by omega : 8 ≠ 10),
          hne (by omega : 9 ≠ 10), νC, σC, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide] at hp1 hm1 hlt1 hp2 hm2 hlt2 hall
        exact ⟨c, d, R, ⟨k₁, r₁, ⟨p₁, hp1, hm1⟩, hlt1⟩, ⟨k₂, r₂, ⟨p₂, hp2, hm2⟩, hlt2⟩, hall⟩
      · rintro ⟨c, d, R, ⟨k₁, r₁, ⟨p₁, hp1, hm1⟩, hlt1⟩, ⟨k₂, r₂, ⟨p₂, hp2, hm2⟩, hlt2⟩, hall⟩
        refine ⟨c, d, R, k₁, r₁, p₁, k₂, r₂, p₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          try rw [eval_fRatAddInvLt hRCA (by omega) (by omega) (by omega)]
          try rw [eval_fAllPrev hRCA (by omega) (by omega) (by omega) (by omega) (by omega)]
          simp only [Function.update_self,
            hne (by omega : 0 ≠ 2), hne (by omega : 0 ≠ 3), hne (by omega : 0 ≠ 4),
            hne (by omega : 0 ≠ 5), hne (by omega : 0 ≠ 6), hne (by omega : 0 ≠ 7),
            hne (by omega : 0 ≠ 8), hne (by omega : 0 ≠ 9), hne (by omega : 0 ≠ 10),
            hne (by omega : 1 ≠ 0), hne (by omega : 1 ≠ 2), hne (by omega : 1 ≠ 3),
            hne (by omega : 1 ≠ 4), hne (by omega : 1 ≠ 5), hne (by omega : 1 ≠ 6),
            hne (by omega : 1 ≠ 7), hne (by omega : 1 ≠ 8), hne (by omega : 1 ≠ 9),
            hne (by omega : 1 ≠ 10),
            hne (by omega : 2 ≠ 3), hne (by omega : 2 ≠ 4), hne (by omega : 2 ≠ 5),
            hne (by omega : 2 ≠ 6), hne (by omega : 2 ≠ 7), hne (by omega : 2 ≠ 8),
            hne (by omega : 2 ≠ 9), hne (by omega : 2 ≠ 10),
            hne (by omega : 3 ≠ 4), hne (by omega : 3 ≠ 5), hne (by omega : 3 ≠ 6),
            hne (by omega : 3 ≠ 7), hne (by omega : 3 ≠ 8), hne (by omega : 3 ≠ 9),
            hne (by omega : 3 ≠ 10),
            hne (by omega : 4 ≠ 5), hne (by omega : 4 ≠ 6), hne (by omega : 4 ≠ 7),
            hne (by omega : 4 ≠ 8), hne (by omega : 4 ≠ 9), hne (by omega : 4 ≠ 10),
            hne (by omega : 5 ≠ 6), hne (by omega : 5 ≠ 7), hne (by omega : 5 ≠ 8),
            hne (by omega : 5 ≠ 9), hne (by omega : 5 ≠ 10),
            hne (by omega : 6 ≠ 7), hne (by omega : 6 ≠ 8), hne (by omega : 6 ≠ 9),
            hne (by omega : 6 ≠ 10),
            hne (by omega : 7 ≠ 8), hne (by omega : 7 ≠ 9), hne (by omega : 7 ≠ 10),
            hne (by omega : 8 ≠ 9), hne (by omega : 8 ≠ 10),
            hne (by omega : 9 ≠ 10), νC, σC, ↓reduceIte,
            show (1 : ℕ) ≠ 0 by decide]
          first | exact hp1 | exact hm1 | exact hlt1 | exact hp2 | exact hm2 | exact hlt2 | exact hall
    have hInd : ∀ t : M.N, evalFormula M (Function.update νC 0 t) σC fCov := by
      apply hRCA.2.1 fCov 0 νC σC hσC isSigma01_fCov
      · rw [hCov_eval M.zero]
        obtain ⟨c, d, hc, hd⟩ := exists_rat_bounds hRCA hx
        exact ⟨c, d, M.zero, hc, hd, fun k hk _ => False.elim (not_lt_zero_m hRCA k hk)⟩
      · intro t iht
        rw [hCov_eval t] at iht
        rw [hCov_eval (M.add t M.one)]
        rcases iht with ⟨c, d, R, hc, hd, hall⟩
        let i := fstM hRCA t
        let j := sndM hRCA t
        by_cases hi : M.le i n
        · have hcd : RatLt M c d := ratLt_of_ratLtReal_of_realLtRat hRCA hx hc hd
          have hPsi_t : Psi M hRCA n X i j c d R := by
            refine ⟨hcd, ?_⟩
            rw [pairM_fstM_sndM hRCA t]
            exact hall
          let l := pairM hRCA c (pairM hRCA d R)
          let m := pairM hRCA j l
          have hopenY : InOpen M x (Slice M (Slice M Y i) m) := by
            by_contra hcl
            exact hNotCov i hi ⟨m, hcl⟩
          rcases hopenY with ⟨u, v, huv, hu, hv⟩
          rw [mem_slice_slice_iff hRCA] at huv
          rcases (hY_char i j c d R u v).mp huv with hnotPsi | hrX | hvc | hdu
          · exact False.elim (hnotPsi hPsi_t)
          · have ⟨c₀, hcc₀, huc₀, hc₀x⟩ :
                ∃ c₀ : M.N, RatLe M c c₀ ∧ RatLe M u c₀ ∧ RatLtReal M c₀ x := by
              rcases ratLe_total hRCA c u with hcu | huc
              · exact ⟨u, hcu, ratLe_refl hRCA u, hu⟩
              · exact ⟨c, ratLe_refl hRCA c, huc, hc⟩
            have ⟨d₀, hd₀d, hd₀v, hxd₀⟩ :
                ∃ d₀ : M.N, RatLe M d₀ d ∧ RatLe M d₀ v ∧ RealLtRat M x d₀ := by
              rcases ratLe_total hRCA d v with hdv | hvd
              · exact ⟨d, ratLe_refl hRCA d, hdv, hd⟩
              · exact ⟨v, hvd, ratLe_refl hRCA v, hv⟩
            obtain ⟨c', hc₀c', hc'x⟩ := exists_rat_between_left hRCA hc₀x
            obtain ⟨d', hxd', hd'd₀⟩ := exists_rat_between_right hRCA hxd₀
            let r_t := pairM hRCA u v
            let R' := M.add (M.add R r_t) M.one
            refine ⟨c', d', R', hc'x, hxd', ?_⟩
            intro k hk hik
            rcases (lt_succ_iff_le hRCA k t).mp hk with hlt | rfl
            · rcases hall k hlt hik with ⟨r, hrR, hmem, hrc, hdr⟩
              refine ⟨r, ?_, hmem, ?_, ?_⟩
              · exact lt_succ_of_lt_m hRCA
                  (lt_of_lt_of_le_m hRCA hrR (le_add_right_m hRCA R r_t))
              · exact ratLt_of_ratLe_of_ratLt hRCA
                  (ratLe_of_ratLt hRCA (ratLt_of_ratLt_of_ratLe hRCA hrc hcc₀)) hc₀c'
              · exact ratLt_of_ratLt_of_ratLe hRCA hd'd₀
                  (ratLe_of_ratLt hRCA (ratLt_of_ratLe_of_ratLt hRCA hd₀d hdr))
            · refine ⟨r_t, ?_, ?_, ?_, ?_⟩
              · exact lt_succ_of_le_m hRCA (le_add_left_m hRCA R r_t)
              · exact hrX
              · rw [fstM_pairM hRCA]
                exact ratLt_of_ratLe_of_ratLt hRCA huc₀ hc₀c'
              · rw [sndM_pairM hRCA]
                exact ratLt_of_ratLt_of_ratLe hRCA hd'd₀ hd₀v
          · exact False.elim (not_ratLe_of_ratLt hRCA
              (ratLt_of_ratLtReal_of_realLtRat hRCA hx hc hv) hvc)
          · exact False.elim (not_ratLe_of_ratLt hRCA
              (ratLt_of_ratLtReal_of_realLtRat hRCA hx hu hd) hdu)
        · refine ⟨c, d, R, hc, hd, ?_⟩
          intro k hk hik
          rcases (lt_succ_iff_le hRCA k t).mp hk with hlt | rfl
          · exact hall k hlt hik
          · exact False.elim (hi hik)
    obtain ⟨i₀, hi₀, j₀, hcl₀⟩ := hCover x hx
    have hcov_at := (hCov_eval (M.add (pairM hRCA i₀ j₀) M.one)).mp
      (hInd (M.add (pairM hRCA i₀ j₀) M.one))
    rcases hcov_at with ⟨c, d, R, hc, hd, hall⟩
    have hfst : fstM hRCA (pairM hRCA i₀ j₀) = i₀ := fstM_pairM hRCA i₀ j₀
    have hsnd : sndM hRCA (pairM hRCA i₀ j₀) = j₀ := sndM_pairM hRCA i₀ j₀
    rcases hall (pairM hRCA i₀ j₀) (lt_succ_self_m hRCA _) (by rw [hfst]; exact hi₀) with
      ⟨r, _, hrX, hrc, hdr⟩
    rw [hfst, hsnd] at hrX
    apply hcl₀
    refine ⟨fstM hRCA r, sndM hRCA r, ?_,
      ratLtReal_mono hRCA (ratLe_of_ratLt hRCA hrc) hc,
      realLtRat_mono hRCA hd (ratLe_of_ratLt hRCA hdr)⟩
    rw [mem_slice_slice_iff hRCA, pairM_fstM_sndM hRCA]
    exact hrX
  · intro i _ x _ ⟨m, hm⟩
    exact ⟨fstM hRCA m, hY_sub i m x hm⟩

end MainProof

end OMA_P_mo_515131

theorem OMA.solution : type_of% @OMA.S_mo_515131.main :=
  fun _ hATR0 => OMA_P_mo_515131.rca0_proves_covering_reduction hATR0.1

