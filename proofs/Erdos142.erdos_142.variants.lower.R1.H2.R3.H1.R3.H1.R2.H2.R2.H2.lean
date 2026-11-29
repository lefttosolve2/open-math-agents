import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R2

/-!
A colouring of `ℕ` with `3 ^ k` colours in which every monochromatic three-term progression
`a, a + t, a + 2t` has `12 ^ k ∣ t`.

Base case: the residue colouring `tab` of `ZMod 12` (colours `0 0 1 0 0 1 1 2 2 1 2 2`) has no
monochromatic progression `u, u + v, u + 2v` with `v ≠ 0` (a finite check). Inductive step: colour `a`
by the pair (`tab (a % 12)`, colour of `a / 12`). A monochromatic progression has the same lowest
digit colour, so `12 ∣ t`; then `a / 12, (a + t) / 12, (a + 2t) / 12` is a progression with difference
`t / 12`, monochromatic for the old colouring, so `12 ^ k ∣ t / 12`.
-/

namespace OMA.S142col

/-- A 3-colouring of the residues mod 12 without non-trivial monochromatic 3-term progressions. -/
def tab : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 1
  | 10 => 2
  | 11 => 2
  | _ => 0

lemma tab_lt (u : ℕ) : tab u < 3 := by
  unfold tab
  split <;> omega

lemma tab_check : ∀ u < 12, ∀ v < 12, tab u = tab ((u + v) % 12) →
    tab ((u + v) % 12) = tab ((u + 2 * v) % 12) → v = 0 := by
  decide

lemma key (x t : ℕ) (h1 : tab (x % 12) = tab ((x + t) % 12))
    (h2 : tab ((x + t) % 12) = tab ((x + 2 * t) % 12)) : t % 12 = 0 := by
  have e1 : (x + t) % 12 = (x % 12 + t % 12) % 12 := Nat.add_mod _ _ _
  have e2 : (x + 2 * t) % 12 = (x % 12 + 2 * (t % 12)) % 12 := by omega
  rw [e1] at h1 h2
  rw [e2] at h2
  exact tab_check _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h1 h2

theorem colouring (k : ℕ) : ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) →
    c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ t _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun a => ⟨tab (a % 12) + 3 * (c (a / 12)).val, ?_⟩, ?_⟩
    · have h1 := (c (a / 12)).isLt
      have h2 := tab_lt (a % 12)
      rw [pow_succ]
      generalize 3 ^ k = M at *
      omega
    · intro a t h1 h2
      simp only [Fin.ext_iff] at h1 h2
      have b1 := tab_lt (a % 12)
      have b2 := tab_lt ((a + t) % 12)
      have b3 := tab_lt ((a + 2 * t) % 12)
      have e1 : tab (a % 12) = tab ((a + t) % 12) := by omega
      have e2 : tab ((a + t) % 12) = tab ((a + 2 * t) % 12) := by omega
      have f1 : (c (a / 12)).val = (c ((a + t) / 12)).val := by omega
      have f2 : (c ((a + t) / 12)).val = (c ((a + 2 * t) / 12)).val := by omega
      obtain ⟨s, rfl⟩ : 12 ∣ t := Nat.dvd_of_mod_eq_zero (key a t e1 e2)
      have q1 : (a + 12 * s) / 12 = a / 12 + s := by omega
      have q2 : (a + 2 * (12 * s)) / 12 = a / 12 + 2 * s := by omega
      rw [q1] at f1 f2
      rw [q2] at f2
      have hs := hc (a / 12) s (Fin.ext f1) (Fin.ext f2)
      rw [pow_succ, mul_comm (12 ^ k) 12]
      exact Nat.mul_dvd_mul_left 12 hs

end OMA.S142col

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R2.H2 :=
  fun k => OMA.S142col.colouring k
