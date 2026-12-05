import OMAReductions.R_oeis_a224794_R1

namespace CubeSum

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else td n f (d + 1)

def isP (n : ℕ) : Bool := decide (2 ≤ n) && td n n 2

theorem td_sound (n : ℕ) : ∀ f d : ℕ, td n f d = true →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [td] at h
  | succ f ih =>
    intro d h m hm hmm hdvd
    unfold td at h
    split at h
    · rename_i hlt
      have := Nat.mul_le_mul hm hm
      omega
    · split at h
      · simp at h
      · rename_i hne
        rcases Nat.eq_or_lt_of_le hm with rfl | hl
        · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hl hmm hdvd

theorem td_complete (n : ℕ) (hn : n.Prime) : ∀ f d : ℕ, 2 ≤ d → d ≤ n → n < f + d → td n f d = true := by
  intro f
  induction f with
  | zero => intro d _ h1 h2; omega
  | succ f ih =>
    intro d hd hdn hf
    unfold td
    split
    · rfl
    · rename_i hlt
      have hdlt : d < n := by
        rcases Nat.eq_or_lt_of_le hdn with rfl | h
        · exact absurd (Nat.le_mul_self d) (by
            intro _
            have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
            omega)
        · exact h
      split
      · rename_i hz
        have := (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero hz)
        omega
      · exact ih (d + 1) (by omega) hdlt (by omega)

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true] at h
  have h2 := of_decide_eq_true h.1
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h2, fun m hm hs => td_sound n n 2 h.2 m hm (Nat.le_sqrt.1 hs)⟩

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  refine ⟨isP_sound n, fun h => ?_⟩
  unfold isP
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true h.two_le, td_complete n h n 2 le_rfl h.two_le (by omega)⟩

def run (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => g s
  | d + 1, s => run g d s && run g d (s + 2 ^ d)

theorem run_spec (g : ℕ → Bool) : ∀ d s : ℕ, run g d s = true → ∀ x, s ≤ x → x < s + 2 ^ d → g x = true := by
  intro d
  induction d with
  | zero =>
    intro s h x h1 h2
    have : x = s := by simp at h2; omega
    subst this
    exact h
  | succ d ih =>
    intro s h x h1 h2
    unfold run at h
    rw [Bool.and_eq_true] at h
    by_cases hx : x < s + 2 ^ d
    · exact ih s h.1 x h1 hx
    · refine ih (s + 2 ^ d) h.2 x (by omega) ?_
      rw [pow_succ] at h2
      omega

def ok (m : ℕ) : Bool := decide (m % 2 = 0) || decide (300 < m) ||
  (List.range 7).any (fun c => decide (m = c ^ 3)) ||
  (List.range 332).any (fun q => isP q && decide ((m + q ^ 3) % 2 = 0) && isP ((m + q ^ 3) / 2))

set_option maxRecDepth 100000 in
theorem table : run ok 9 0 = true := by decide +kernel

end CubeSum

theorem OMA.solution : OMA.R_oeis_a224794_R1.H1 := by
  intro m hm hodd hc
  have h := CubeSum.run_spec _ 9 0 CubeSum.table m (Nat.zero_le _) (by omega)
  unfold CubeSum.ok at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
  rcases h with ((h | h) | ⟨c, _, h⟩) | ⟨q, _, ⟨a, e⟩, b⟩
  · rw [Nat.odd_iff] at hodd
    omega
  · omega
  · exact absurd ⟨c, h⟩ hc
  · exact ⟨_, q, CubeSum.isP_sound _ b, CubeSum.isP_sound _ a, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e)⟩
