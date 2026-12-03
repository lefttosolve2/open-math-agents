import OMAStatements.S_mo_454576
import Mathlib

namespace OMA.W204

lemma two_choose (x : ℕ) : 2 * x.choose 2 + x = x * x := by
  induction x with
  | zero => simp
  | succ y ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

lemma choose_eq (m a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (h : a.choose 2 + (m - a).choose 2 = b.choose 2 + (m - b).choose 2) :
    a = b ∨ a + b = m := by
  obtain ⟨a', rfl⟩ : ∃ a', m = a + a' := ⟨m - a, by omega⟩
  obtain ⟨b', hb'⟩ : ∃ b', a + a' = b + b' := ⟨a + a' - b, by omega⟩
  have e1 : a + a' - a = a' := by omega
  have e3 : a + a' - b = b' := by omega
  rw [e1, e3] at h
  have q1 := two_choose a
  have q2 := two_choose a'
  have q3 := two_choose b
  have q4 := two_choose b'
  have e2 : a * a + a' * a' = b * b + b' * b' := by nlinarith
  have z1 : (a : ℤ) + a' = b + b' := by exact_mod_cast hb'
  have z2 : (a : ℤ) * a + a' * a' = b * b + b' * b' := by exact_mod_cast e2
  have z : 2 * (((a : ℤ) - b) * ((a : ℤ) - b')) = 0 := by
    linear_combination z2 + ((a : ℤ) - a' - b - b') * z1
  have z' : ((a : ℤ) - b) * ((a : ℤ) - b') = 0 := by linarith
  rcases mul_eq_zero.mp z' with w | w
  · left; omega
  · right; omega

lemma card_filter_le (m c N : ℕ) :
    (Finset.univ.filter (fun s : Finset (Fin m) =>
        c + s.card.choose 2 + (m - s.card).choose 2 = N)).card ≤ 2 * m.choose (m / 2) := by
  classical
  set F := Finset.univ.filter (fun s : Finset (Fin m) =>
        c + s.card.choose 2 + (m - s.card).choose 2 = N) with hF
  rcases F.eq_empty_or_nonempty with h | ⟨s0, hs0⟩
  · rw [h]; simp
  · have hs0' := (Finset.mem_filter.mp hs0).2
    set k := s0.card with hk
    have hkm : k ≤ m := by
      have := Finset.card_le_univ s0; simpa using this
    have hsub : F ⊆ Finset.powersetCard k Finset.univ ∪
        Finset.powersetCard (m - k) Finset.univ := by
      intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      have hsm : s.card ≤ m := by
        have := Finset.card_le_univ s; simpa using this
      have heq : s.card.choose 2 + (m - s.card).choose 2 = k.choose 2 + (m - k).choose 2 := by
        omega
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
      rcases choose_eq m s.card k hsm hkm heq with h1 | h1
      · left; exact ⟨Finset.subset_univ _, h1⟩
      · right; exact ⟨Finset.subset_univ _, by omega⟩
    calc F.card ≤ (Finset.powersetCard k Finset.univ ∪
          Finset.powersetCard (m - k) (Finset.univ : Finset (Fin m))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card +
          (Finset.powersetCard (m - k) (Finset.univ : Finset (Fin m))).card :=
          Finset.card_union_le _ _
      _ = m.choose k + m.choose (m - k) := by
          rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ 2 * m.choose (m / 2) := by
          have := Nat.choose_le_middle k m
          have := Nat.choose_le_middle (m - k) m
          omega

end OMA.W204

open OMA.W204 in
theorem OMA.solution : type_of% @OMA.S_mo_454576.main := by
  intro n L N
  unfold OMA.S_mo_454576.assignmentCount
  apply Finset.sum_le_sum
  intro m _
  apply Nat.mul_le_mul_left
  calc _ ≤ (Finset.univ : Finset (Fin (n - m) → Fin L)).card • (2 * m.choose (m / 2)) :=
        Finset.sum_le_card_nsmul _ _ _ (fun w _ => card_filter_le m _ N)
    _ = L ^ (n - m) * (2 * m.choose (m / 2)) := by
        rw [smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
