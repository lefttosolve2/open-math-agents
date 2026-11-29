import OMAReductions.R_oeis_a373646_R1
import Mathlib

/-!
If `p + polygonal k = 8541224` then `k ≤ 1033`. For each such `k` the number
`p = 8541224 - polygonal k` is not practical: there is a witness `w ≤ p` exceeding the sum of all
divisors of `p` up to `w`, so `w` is not a sum of distinct divisors. The 1034 witnesses are checked
in the kernel in blocks of 100.
-/

namespace A373646Member

/-- The sum of the divisors of `p` that are at most `m`. -/
private def sdl (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (if p % (m + 1) = 0 then m + 1 else 0) + sdl p m

private theorem sdl_eq (p m : ℕ) :
    sdl p m = ∑ d ∈ (Finset.range (m + 1)).filter (fun d => d ∣ p), d := by
  induction m with
  | zero =>
    simp only [sdl]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    omega
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : m + 1 ∣ p
    · rw [if_pos h, Finset.sum_insert (by simp), ← ih]
      simp [sdl, Nat.mod_eq_zero_of_dvd h]
    · rw [if_neg h, ← ih]
      have : ¬ p % (m + 1) = 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
      simp [sdl, this]

theorem not_practical (p w : ℕ) (hw : w ≤ p) (h : sdl p w < w) :
    ¬ OMA.S_oeis_a373646.IsPractical p := by
  rintro ⟨-, hall⟩
  obtain ⟨s, hs, hsum⟩ := hall w hw
  have hsub : s ⊆ (Finset.range (w + 1)).filter (fun d => d ∣ p) := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.dvd_of_mem_divisors (hs hi)⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [← sdl_eq, hsum] at hle
  omega

private def wl : List ℕ :=
  [16, 2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2,
    4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 128, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4,
    2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2,
    32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 512, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8,
    2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2,
    4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 128, 2, 4, 2, 8, 2, 4,
    2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2,
    8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 256,
    2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 559, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2,
    4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4,
    2, 8, 2, 4, 2, 128, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2,
    16, 2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8,
    2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 2048, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2,
    4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2,
    32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 128, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8,
    2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2,
    4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 256, 2, 4, 2, 8, 2, 4,
    2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 1135, 2, 4, 2,
    8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 128,
    2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4,
    2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2,
    8, 2, 4, 2, 512, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16,
    2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4,
    2, 16, 2, 4, 2, 8, 2, 4, 2, 128, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2,
    8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32,
    2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 256, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2,
    4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4,
    2, 8, 2, 4, 2, 559, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 128, 2, 4, 2, 8, 2, 4, 2,
    16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8,
    2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 1024, 2,
    4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2,
    64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8,
    2, 4, 2, 128, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2, 16, 2,
    4, 2, 8, 2, 4, 2, 64, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8, 2, 4, 2,
    16, 2, 4, 2, 8, 2, 4, 2, 256, 2, 4, 2, 8, 2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 32, 2, 4, 2, 8,
    2, 4, 2, 16, 2, 4, 2, 8, 2, 4, 2, 64, 2]

private def chk (k : ℕ) : Bool :=
  decide (1034 ≤ k) || (decide (k * (16 * k - 14) / 2 ≤ 8541224) &&
    decide (wl.getD k 0 ≤ 8541224 - k * (16 * k - 14) / 2) &&
    decide (sdl (8541224 - k * (16 * k - 14) / 2) (wl.getD k 0) < wl.getD k 0))

private def run (a : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => chk a && run (a + 1) len

private theorem run_spec (a len : ℕ) (h : run a len = true) (n : ℕ) (lo : a ≤ n)
    (hi : n < a + len) : chk n = true := by
  induction len generalizing a with
  | zero => omega
  | succ len ih =>
    simp only [run, Bool.and_eq_true] at h
    by_cases e : n = a
    · rw [e]; exact h.1
    · exact ih (a + 1) h.2 (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked (b : Fin 11) : run (100 * b.val) 100 = true := by
  fin_cases b <;> decide +kernel

theorem none (p k : ℕ) (hp : OMA.S_oeis_a373646.IsPractical p)
    (h : p + OMA.S_oeis_a373646.polygonal k = 8541224) : False := by
  unfold OMA.S_oeis_a373646.polygonal at h
  have hk : k < 1034 := by
    by_contra hge
    have h1 : 1034 * (16 * 1034 - 14) ≤ k * (16 * k - 14) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hb : k / 100 < 11 := by omega
  have hc := run_spec _ 100 (checked ⟨k / 100, hb⟩) k (by dsimp only; omega) (by dsimp only; omega)
  simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc | ⟨⟨h1, h2⟩, h3⟩
  · omega
  have hpe : p = 8541224 - k * (16 * k - 14) / 2 := by omega
  rw [hpe] at hp
  exact not_practical _ _ h2 h3 hp

end A373646Member

theorem OMA.solution : OMA.R_oeis_a373646_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, hp, h⟩
  exact A373646Member.none p k hp h
