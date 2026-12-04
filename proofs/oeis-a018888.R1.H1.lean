import OMAReductions.R_oeis_a018888_R1

namespace OMA.P018888

open scoped Pointwise

def C : Finset ℕ := (Finset.range 8).image fun i : ℕ => i ^ 3

theorem hC (y : ℕ) : y ∈ C ↔ y = 0 ∨ y = 1 ∨ y = 8 ∨ y = 27 ∨ y = 64 ∨ y = 125 ∨ y = 216 ∨ y = 343 := by
  simp only [C, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩,
      ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩]

def M : ℕ → ℕ
  | 0 => 1
  | k + 1 => M k ||| M k <<< 1 ||| M k <<< 8 ||| M k <<< 27 ||| M k <<< 64 |||
      M k <<< 125 ||| M k <<< 216 ||| M k <<< 343

theorem ex (P : ℕ → Prop) (c n : ℕ) : (∃ x, P x ∧ x + c = n) ↔ (c ≤ n ∧ P (n - c)) :=
  ⟨fun ⟨x, hx, e⟩ => ⟨by omega, by rwa [show n - c = x by omega]⟩,
    fun ⟨h1, h2⟩ => ⟨n - c, h2, by omega⟩⟩

theorem memM (k n : ℕ) : n ∈ k • C ↔ (M k).testBit n = true := by
  induction k generalizing n with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero, M]
    cases n <;> simp [Nat.testBit_succ]
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add]
    simp only [hC, M, Nat.testBit_or,
      Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rw [ih] at hx
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hx]
    · intro h
      rcases h with ((((((h | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩) |
        ⟨h1, h⟩
      · exact ⟨n, (ih n).2 h, 0, by simp [hC], by simp⟩
      · exact ⟨n - 1, (ih _).2 h, 1, by simp [hC], by omega⟩
      · exact ⟨n - 8, (ih _).2 h, 8, by simp [hC], by omega⟩
      · exact ⟨n - 27, (ih _).2 h, 27, by simp [hC], by omega⟩
      · exact ⟨n - 64, (ih _).2 h, 64, by simp [hC], by omega⟩
      · exact ⟨n - 125, (ih _).2 h, 125, by simp [hC], by omega⟩
      · exact ⟨n - 216, (ih _).2 h, 216, by simp [hC], by omega⟩
      · exact ⟨n - 343, (ih _).2 h, 343, by simp [hC], by omega⟩

theorem chk : ∀ n < 455, ((M 7).testBit n = false ↔
    n ∈ ({15, 22, 23, 50, 114, 167, 175, 186, 212, 231, 238, 239, 303, 364, 420, 428, 454} :
      Finset ℕ)) := by
  decide +kernel

end OMA.P018888

theorem OMA.solution : OMA.R_oeis_a018888_R1.H1 := by
  unfold OMA.R_oeis_a018888_R1.H1
  ext n
  rw [Finset.mem_sdiff, Finset.mem_range, show (Finset.range 8).image (fun i : ℕ => i ^ 3) =
    OMA.P018888.C from rfl, OMA.P018888.memM]
  constructor
  · rintro ⟨h1, h2⟩
    exact (OMA.P018888.chk n h1).1 (by simpa using h2)
  · intro h
    have h1 : n < 455 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
    exact ⟨h1, by simpa using (OMA.P018888.chk n h1).2 h⟩
