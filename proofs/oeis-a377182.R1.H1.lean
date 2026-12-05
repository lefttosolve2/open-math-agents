import OMAReductions.R_oeis_a377182_R1

-- Step oeis-a377182.R1.H1: hypothesis H1 of reduction oeis-a377182.R1
-- Credit: @semyonfox
-- H1 := ∃ a : ℕ → ℕ, Valid a ∧ ∀ b, Valid b → a = b ∨ Earlier a b

open OMA.S_oeis_a377182

namespace A377182Greedy

section

open Classical

theorem valid_ex : Valid (fun i => 2 * i + 2) := by
  refine ⟨fun i j h => by simp only at h; omega, fun i => Nat.succ_pos _, ?_, fun i => ?_⟩
  · intro i j h
    simp only [remainder] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · simp only [remainder]
    rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, ?_⟩
    have h2 : 2 ∣ Nat.gcd (2 * (i + 2) + 2) (2 * i + 2) :=
      Nat.dvd_gcd ⟨i + 3, by ring⟩ ⟨i + 1, by ring⟩
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) h2
    omega

/-- the first `n` values of `f` start some valid sequence -/
def Ext (f : ℕ → ℕ) (n : ℕ) : Prop := ∃ b, Valid b ∧ ∀ j < n, b j = f j

/-- fix position `n` to the least value that still extends -/
noncomputable def step (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  if h : Ext f n then
    Function.update f n (Nat.find (p := fun v => ∃ b, Valid b ∧ (∀ j < n, b j = f j) ∧ b n = v)
      (by obtain ⟨b, hb, hbf⟩ := h; exact ⟨b n, b, hb, hbf, rfl⟩))
  else f

noncomputable def pre : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n + 1 => step (pre n) n

theorem step_lt (f : ℕ → ℕ) (n j : ℕ) (hj : j < n) : step f n j = f j := by
  unfold step
  split_ifs
  · exact Function.update_of_ne (Nat.ne_of_lt hj) _ _
  · rfl

theorem good : ∀ n, Ext (pre n) n
  | 0 => ⟨_, valid_ex, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1 => by
    have h := good n
    obtain ⟨b, hb, hbf, hbn⟩ :=
      Nat.find_spec (p := fun v => ∃ b, Valid b ∧ (∀ j < n, b j = pre n j) ∧ b n = v)
        (by obtain ⟨b, hb, hbf⟩ := h; exact ⟨b n, b, hb, hbf, rfl⟩)
    refine ⟨b, hb, fun j hj => ?_⟩
    show b j = step (pre n) n j
    unfold step
    rw [dif_pos h]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hj)]; exact hbf j hj
    · rw [Function.update_self]; exact hbn

theorem stable : ∀ n j, j < n → pre n j = pre (j + 1) j
  | 0, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · show step (pre n) n j = _
      rw [step_lt _ _ _ hj]; exact stable n j hj
    · rfl

noncomputable def A (j : ℕ) : ℕ := pre (j + 1) j

theorem ext_A (n : ℕ) : ∃ b, Valid b ∧ ∀ j < n, b j = A j := by
  obtain ⟨b, hb, hbf⟩ := good n
  exact ⟨b, hb, fun j hj => (hbf j hj).trans (stable n j hj)⟩

theorem valid_A : Valid A := by
  refine ⟨fun i k h => ?_, fun i => ?_, fun i k h => ?_, fun i => ?_⟩
  · obtain ⟨b, hb, hbA⟩ := ext_A (i + k + 1)
    exact hb.1 (by rw [hbA i (by omega), hbA k (by omega), h])
  · obtain ⟨b, hb, hbA⟩ := ext_A (i + 1)
    rw [← hbA i (by omega)]; exact hb.2.1 i
  · obtain ⟨b, hb, hbA⟩ := ext_A (i + k + 2)
    apply hb.2.2.1
    simp only [remainder] at h ⊢
    rw [hbA i (by omega), hbA (i + 1) (by omega), hbA k (by omega), hbA (k + 1) (by omega), h]
  · obtain ⟨b, hb, hbA⟩ := ext_A (i + 3)
    have := hb.2.2.2 i
    simp only [remainder] at this ⊢
    rwa [hbA i (by omega), hbA (i + 1) (by omega), hbA (i + 2) (by omega)] at this

theorem A_le (i : ℕ) (b : ℕ → ℕ) (hb : Valid b) (hbA : ∀ j < i, b j = A j) : A i ≤ b i := by
  have h := good i
  show step (pre i) i i ≤ b i
  unfold step
  rw [dif_pos h, Function.update_self]
  apply Nat.find_min'
  exact ⟨b, hb, fun j hj => (hbA j hj).trans (stable i j hj).symm, rfl⟩

theorem lex_least : ∃ a : ℕ → ℕ, Valid a ∧ ∀ b, Valid b → a = b ∨ Earlier a b := by
  refine ⟨A, valid_A, fun b hb => ?_⟩
  by_cases hab : A = b
  · exact Or.inl hab
  · right
    have hex : ∃ i, A i ≠ b i := by
      by_contra hc
      exact hab (funext fun i => not_not.mp fun h => hc ⟨i, h⟩)
    have hpre : ∀ j < Nat.find hex, A j = b j := fun j hj => not_not.mp (Nat.find_min hex hj)
    exact ⟨Nat.find hex, hpre,
      lt_of_le_of_ne (A_le _ b hb fun j hj => (hpre j hj).symm) (Nat.find_spec hex)⟩

end

end A377182Greedy

theorem OMA.solution : OMA.R_oeis_a377182_R1.H1 := A377182Greedy.lex_least
