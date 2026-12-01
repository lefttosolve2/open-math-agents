import OMAStatements.S_arxiv_2209_13571
import Mathlib

namespace OMA.Pow4

lemma not_lt_aux (q : ℕ) (hq : 5 ≤ q) (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d)
    (h : q ^ a + q ^ b = q ^ c + q ^ d) : ¬ a < c := by
  intro hac
  have hqpos : 0 < q := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hac
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hcd
  have hpos : 0 < q ^ a := pow_pos hqpos _
  have h2 : q ^ a * (1 + q ^ k) = q ^ a * (q * (q ^ i + q ^ (i + j))) := by
    calc q ^ a * (1 + q ^ k) = q ^ a + q ^ (a + k) := by ring
      _ = q ^ (a + i + 1) + q ^ (a + i + 1 + j) := h
      _ = q ^ a * (q * (q ^ i + q ^ (i + j))) := by ring
  have h3 : 1 + q ^ k = q * (q ^ i + q ^ (i + j)) := Nat.eq_of_mul_eq_mul_left hpos h2
  have hdvd : q ∣ 1 + q ^ k := ⟨_, h3⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h2' : q ∣ 2 := by simpa using hdvd
    have := Nat.le_of_dvd (by norm_num) h2'
    omega
  · have hqk : q ∣ q ^ k := dvd_pow_self q (by omega)
    have h1 : q ∣ 1 := (Nat.dvd_add_left hqk).mp hdvd
    have := Nat.le_of_dvd (by norm_num) h1
    omega

lemma key (q : ℕ) (hq : 5 ≤ q) (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d)
    (h : q ^ a + q ^ b = q ^ c + q ^ d) : a = c ∧ b = d := by
  have h1 : ¬ a < c := not_lt_aux q hq a b c d hab hcd h
  have h2 : ¬ c < a := not_lt_aux q hq c d a b hcd hab h.symm
  have hac : a = c := by omega
  subst hac
  refine ⟨rfl, ?_⟩
  have h3 : q ^ b = q ^ d := Nat.add_left_cancel h
  exact Nat.pow_right_injective (by omega : 2 ≤ q) h3

theorem pow_four : ∀ (q : ℕ), 5 ≤ q → ∀ (a b c d : ℕ),
    (q ^ a + q ^ b = q ^ c + q ^ d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    q ^ a ≠ q ^ b + q ^ c + q ^ d := by
  intro q hq a b c d
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    rcases le_total a b with hab | hab
    · rcases le_total c d with hcd | hcd
      · exact Or.inl (key q hq a b c d hab hcd h)
      · have h' : q ^ a + q ^ b = q ^ d + q ^ c := h.trans (add_comm _ _)
        exact Or.inr (key q hq a b d c hab hcd h')
    · rcases le_total c d with hcd | hcd
      · have h' : q ^ b + q ^ a = q ^ c + q ^ d := (add_comm _ _).trans h
        obtain ⟨h1, h2⟩ := key q hq b a c d hab hcd h'
        exact Or.inr ⟨h2, h1⟩
      · have h' : q ^ b + q ^ a = q ^ d + q ^ c :=
          (add_comm _ _).trans (h.trans (add_comm _ _))
        obtain ⟨h1, h2⟩ := key q hq b a d c hab hcd h'
        exact Or.inl ⟨h2, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _
  · intro h
    have hq2 : 1 < q := by omega
    have hqpos : 0 < q := by omega
    have hb : 0 < q ^ b := pow_pos hqpos _
    have hc : 0 < q ^ c := pow_pos hqpos _
    have hd : 0 < q ^ d := pow_pos hqpos _
    have hba : b < a := (Nat.pow_lt_pow_iff_right hq2).mp (by linarith)
    have hca : c < a := (Nat.pow_lt_pow_iff_right hq2).mp (by linarith)
    have hda : d < a := (Nat.pow_lt_pow_iff_right hq2).mp (by linarith)
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    have hb' : q ^ b ≤ q ^ n := Nat.pow_le_pow_right hqpos (by omega)
    have hc' : q ^ c ≤ q ^ n := Nat.pow_le_pow_right hqpos (by omega)
    have hd' : q ^ d ≤ q ^ n := Nat.pow_le_pow_right hqpos (by omega)
    have hn : 0 < q ^ n := pow_pos hqpos _
    have h5 : 5 * q ^ n ≤ q ^ n * q := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ hq
    rw [pow_succ] at h
    linarith

end OMA.Pow4

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571.main := by
  exact OMA.Pow4.pow_four
