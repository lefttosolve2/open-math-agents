import OMAStatements.S_arxiv_2611_34167

namespace OMA.P_arxiv_2611_34167

open OMA.S_arxiv_2611_34167

private lemma reflect {n : ℕ} (u : ZMod n) (r p q : ℕ) (h : p + q + 1 = 2 ^ (r + 1)) :
    neighbour (r + 2) (2 * (p : ZMod n) + u) = 2 * (q : ZMod n) + 1 - u ∧
    neighbour (r + 2) (2 * (p : ZMod n) + 1 - u) = 2 * (q : ZMod n) + u := by
  have hc := congrArg (fun x : ℕ => (x : ZMod n)) h
  push_cast at hc
  constructor <;> unfold neighbour <;> rw [pow_succ] <;> linear_combination -2 * hc

lemma rounds {n : ℕ} (u : ZMod n) (r : ℕ) :
    informed u (r + 1) = progressions u r := by
  induction r with
  | zero =>
      ext x
      simp only [informed, progressions, Set.mem_union, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_ofPred_eq, pow_zero, Nat.lt_one_iff]
      simp only [exists_eq_left, Nat.cast_zero, mul_zero, zero_add]
      rw [show neighbour 1 u = 1 - u by unfold neighbour; ring]
      exact or_congr Iff.rfl eq_comm
  | succ r ih =>
      rw [show r + 1 + 1 = (r + 1) + 1 by rfl, informed, ih]
      ext x
      change (x ∈ progressions u r ∨ x ∈ neighbour (r + 2) '' progressions u r) ↔
        ((∃ p : ℕ, p < 2 ^ (r + 1) ∧ x = 2 * (p : ZMod n) + u) ∨
         (∃ p : ℕ, p < 2 ^ (r + 1) ∧ x = 2 * (p : ZMod n) + 1 - u))
      have hdouble : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      have hw (p : ℕ) (hp : p < 2 ^ (r + 1)) :
          p + (2 ^ (r + 1) - 1 - p) + 1 = 2 ^ (r + 1) := by omega
      constructor
      · rintro (hs | ⟨y, hy, rfl⟩)
        · rcases hs with ⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩
          · exact Or.inl ⟨p, by omega, hpx⟩
          · exact Or.inr ⟨p, by omega, hpx⟩
        · rcases hy with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
          · exact Or.inr ⟨_, by omega, (reflect u r p _ (hw p (by omega))).1⟩
          · exact Or.inl ⟨_, by omega, (reflect u r p _ (hw p (by omega))).2⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · by_cases hlow : p < 2 ^ r
          · exact Or.inl (Or.inl ⟨p, hlow, rfl⟩)
          · let q := 2 ^ (r + 1) - 1 - p
            have hq : q < 2 ^ r := by dsimp [q]; omega
            exact Or.inr ⟨_, Or.inr ⟨q, hq, rfl⟩,
              (reflect u r q p (by have := hw p hp; dsimp [q]; omega)).2⟩
        · by_cases hlow : p < 2 ^ r
          · exact Or.inl (Or.inr ⟨p, hlow, rfl⟩)
          · let q := 2 ^ (r + 1) - 1 - p
            have hq : q < 2 ^ r := by dsimp [q]; omega
            exact Or.inr ⟨_, Or.inl ⟨q, hq, rfl⟩,
              (reflect u r q p (by have := hw p hp; dsimp [q]; omega)).1⟩

end OMA.P_arxiv_2611_34167

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34167.main := by
  intro n k r hn hlo hhi hr u
  exact OMA.P_arxiv_2611_34167.rounds u r