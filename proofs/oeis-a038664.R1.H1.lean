import OMAReductions.R_oeis_a038664_R1
import Mathlib

namespace PtestCore

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

end PtestCore


namespace OMAFaddatA038664

open PtestCore

def gapB (p g : ℕ) : Bool :=
  ptest p && ptest (p + g) && (List.range g).all (fun i => i == 0 || !ptest (p + i))

theorem gap_sound (p g : ℕ) (h : gapB p g = true) :
    Nat.Prime p ∧ Nat.Prime (p + g) ∧ ∀ q : ℕ, p < q → q < p + g → ¬Nat.Prime q := by
  simp only [gapB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨(ptest_iff _).mp h1, (ptest_iff _).mp h2, fun q hq1 hq2 hq => ?_⟩
  rcases h3 (q - p) (by omega) with h | h
  · omega
  · rw [show p + (q - p) = q by omega, (ptest_iff q).mpr hq] at h
    exact absurd h (by decide)

end OMAFaddatA038664

open OMAFaddatA038664 in
theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := by
  intro n h1 h40
  interval_cases n
  · exact ⟨3, gap_sound 3 (2 * 1) (by decide +kernel)⟩
  · exact ⟨7, gap_sound 7 (2 * 2) (by decide +kernel)⟩
  · exact ⟨23, gap_sound 23 (2 * 3) (by decide +kernel)⟩
  · exact ⟨89, gap_sound 89 (2 * 4) (by decide +kernel)⟩
  · exact ⟨139, gap_sound 139 (2 * 5) (by decide +kernel)⟩
  · exact ⟨199, gap_sound 199 (2 * 6) (by decide +kernel)⟩
  · exact ⟨113, gap_sound 113 (2 * 7) (by decide +kernel)⟩
  · exact ⟨1831, gap_sound 1831 (2 * 8) (by decide +kernel)⟩
  · exact ⟨523, gap_sound 523 (2 * 9) (by decide +kernel)⟩
  · exact ⟨887, gap_sound 887 (2 * 10) (by decide +kernel)⟩
  · exact ⟨1129, gap_sound 1129 (2 * 11) (by decide +kernel)⟩
  · exact ⟨1669, gap_sound 1669 (2 * 12) (by decide +kernel)⟩
  · exact ⟨2477, gap_sound 2477 (2 * 13) (by decide +kernel)⟩
  · exact ⟨2971, gap_sound 2971 (2 * 14) (by decide +kernel)⟩
  · exact ⟨4297, gap_sound 4297 (2 * 15) (by decide +kernel)⟩
  · exact ⟨5591, gap_sound 5591 (2 * 16) (by decide +kernel)⟩
  · exact ⟨1327, gap_sound 1327 (2 * 17) (by decide +kernel)⟩
  · exact ⟨9551, gap_sound 9551 (2 * 18) (by decide +kernel)⟩
  · exact ⟨30593, gap_sound 30593 (2 * 19) (by decide +kernel)⟩
  · exact ⟨19333, gap_sound 19333 (2 * 20) (by decide +kernel)⟩
  · exact ⟨16141, gap_sound 16141 (2 * 21) (by decide +kernel)⟩
  · exact ⟨15683, gap_sound 15683 (2 * 22) (by decide +kernel)⟩
  · exact ⟨81463, gap_sound 81463 (2 * 23) (by decide +kernel)⟩
  · exact ⟨28229, gap_sound 28229 (2 * 24) (by decide +kernel)⟩
  · exact ⟨31907, gap_sound 31907 (2 * 25) (by decide +kernel)⟩
  · exact ⟨19609, gap_sound 19609 (2 * 26) (by decide +kernel)⟩
  · exact ⟨35617, gap_sound 35617 (2 * 27) (by decide +kernel)⟩
  · exact ⟨82073, gap_sound 82073 (2 * 28) (by decide +kernel)⟩
  · exact ⟨44293, gap_sound 44293 (2 * 29) (by decide +kernel)⟩
  · exact ⟨43331, gap_sound 43331 (2 * 30) (by decide +kernel)⟩
  · exact ⟨34061, gap_sound 34061 (2 * 31) (by decide +kernel)⟩
  · exact ⟨89689, gap_sound 89689 (2 * 32) (by decide +kernel)⟩
  · exact ⟨162143, gap_sound 162143 (2 * 33) (by decide +kernel)⟩
  · exact ⟨134513, gap_sound 134513 (2 * 34) (by decide +kernel)⟩
  · exact ⟨173359, gap_sound 173359 (2 * 35) (by decide +kernel)⟩
  · exact ⟨31397, gap_sound 31397 (2 * 36) (by decide +kernel)⟩
  · exact ⟨404597, gap_sound 404597 (2 * 37) (by decide +kernel)⟩
  · exact ⟨212701, gap_sound 212701 (2 * 38) (by decide +kernel)⟩
  · exact ⟨188029, gap_sound 188029 (2 * 39) (by decide +kernel)⟩
  · exact ⟨542603, gap_sound 542603 (2 * 40) (by decide +kernel)⟩
