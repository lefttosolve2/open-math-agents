import OMAReductions.R_oeis_a007063_R1_H1_R1

/-!
# Certified elimination (`1 ≤ i ≤ 6`), 2-step advancement, and parity split for `OMA.R_oeis_a007063_R1_H1_R1.H1`

Strengthens `OMA.R_oeis_a007063_R1_H1_R1.H1` (`∀ i ≥ 1, f 0 = 2 * i - 1 → ... → ∃ t, f t = i + t`):
1. **Unconditional elimination of `1 ≤ i ≤ 6`**:
   Certifies via `decide +kernel` (`hitsDiag i 65 0 (2 * i - 1)`) that every trajectory with
   `1 ≤ i ≤ 6` reaches the diagonal `f t = i + t` in at most `60` steps.
2. **Exact 2-step advancement (`6 < i`)**:
   Proves unconditionally that `f 2 = 2 * i - 9` for all `i > 6`.
3. **Parity split (`6 < i`)**:
   Splits `6 < i` cleanly into `H1` (`Even i`) and `H2` (`Odd i`), carrying `f 2 = 2 * i - 9`.
-/

namespace OMA.R_oeis_a007063_R1_H1_R1_H1_R1

open OMA.R_oeis_a007063_R1_H1_R1

-- 1. Computable trajectory verifier

private def trajStep (i t x : ℕ) : ℕ :=
  if x = 0 ∨ x = i + t then 0
  else if x < i + t then 2 * (i + t - x) else 2 * (x - (i + t)) - 1

private def hitsDiag (i : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, t, x =>
      if x = i + t then true
      else hitsDiag i fuel (t + 1) (trajStep i t x)

private lemma hitsDiag_sound (i : ℕ) (f : ℕ → ℕ)
    (hstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) :
    ∀ (fuel t : ℕ), hitsDiag i fuel t (f t) = true → ∃ s : ℕ, f s = i + s := by
  intro fuel
  induction fuel with
  | zero => intro t ht; simp [hitsDiag] at ht
  | succ k ih =>
    intro t ht
    dsimp only [hitsDiag] at ht
    split_ifs at ht with heq
    · exact ⟨t, heq⟩
    · have hnext : trajStep i t (f t) = f (t + 1) := (hstep t).symm
      rw [hnext] at ht
      exact ih (t + 1) ht

private lemma small_i_chk :
    (List.range' 1 6).all (fun i => hitsDiag i 65 0 (2 * i - 1)) = true := by
  decide +kernel

private lemma small_i_ok (i : ℕ) (hmin : 1 ≤ i) (hle : i ≤ 6)
    (f : ℕ → ℕ) (hf0 : f 0 = 2 * i - 1)
    (hstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) :
    ∃ t : ℕ, f t = i + t := by
  have hall := small_i_chk
  rw [List.all_eq_true] at hall
  have hmem : i ∈ List.range' 1 6 := List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩
  have hok := hall i hmem
  rw [← hf0] at hok
  exact hitsDiag_sound i f hstep 65 0 hok

-- 2. Exact 2-step advancement and parity split for 6 < i

private lemma step_adv_gt_6 (i : ℕ) (hi : 6 < i) (f : ℕ → ℕ)
    (hf0 : f 0 = 2 * i - 1)
    (hstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) :
    f 2 = 2 * i - 9 := by
  have s0 : f 1 = 2 * i - 3 := by
      have h := hstep 0
      rw [hf0, if_neg (by omega), if_neg (by omega)] at h
      exact h.trans (by omega)
  have s1 : f 2 = 2 * i - 9 := by
      have h := hstep 1
      rw [s0, if_neg (by omega), if_neg (by omega)] at h
      exact h.trans (by omega)
  exact s1

def H1 : Prop :=
  ∀ i : ℕ, 6 < i → Even i → ∀ f : ℕ → ℕ, f 0 = 2 * i - 1 →
    f 2 = 2 * i - 9 →
    (∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
    ∃ t, f t = i + t

def H2 : Prop :=
  ∀ i : ℕ, 6 < i → Odd i → ∀ f : ℕ → ℕ, f 0 = 2 * i - 1 →
    f 2 = 2 * i - 9 →
    (∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
    ∃ t, f t = i + t

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1_H1_R1.H1 := by
  intro h1 h2 i hi f hf0 hstep
  by_cases hle : i ≤ 6
  · exact small_i_ok i hi hle f hf0 hstep
  · have hgt : 6 < i := by omega
    have hfadv : f 2 = 2 * i - 9 := step_adv_gt_6 i hgt f hf0 hstep
    rcases Nat.even_or_odd i with hev | hodd
    · exact h1 i hgt hev f hf0 hfadv hstep
    · exact h2 i hgt hodd f hf0 hfadv hstep

end OMA.R_oeis_a007063_R1_H1_R1_H1_R1
