import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1

/-! Step BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R1.H1. -/

private def st : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, r, c => (r, c)
  | _ + 1, _, 0 => (0, 0)
  | k + 1, r, c + 1 => st k (3 * r / 2) (match r % 2 with | 0 => c + 3 | _ => c)

private def go (k p2 p3 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | m + 1, a, c =>
    match st k (a % p2) c with
    | (_, 0) => 0
    | (r, c' + 1) => go k p2 p3 m (p3 * (a / p2) + r) (c' + 1)

private lemma ok : 0 < go 250 (2 ^ 250) (3 ^ 250) 400 8 1 := by decide +kernel

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1.H1 := by
  intro a ha0 ha n hn
  let E (k : ℕ) := ((Finset.Ico 0 k).filter fun x ↦ Even (a x)).card
  let b (k : ℕ) : ℤ := 3 * (E k : ℤ) - k
  have hb : ∀ k, b (k + 1) = if a k % 2 = 0 then b k + 2 else b k - 1 := by
    intro k
    have hs : E (k + 1) = E k + if a k % 2 = 0 then 1 else 0 := by
      simp only [E, ← Finset.range_eq_Ico, Finset.range_add_one, Finset.filter_insert, Nat.even_iff]
      split_ifs <;> simp [Finset.card_insert_of_notMem]
    dsimp only [b]; rw [hs]; split_ifs <;> push_cast <;> ring
  have hst : ∀ k m q r (c : ℕ), a m = 2 ^ k * q + r → b m + 1 = c → 0 < (st k r c).2 →
      a (m + k) = 3 ^ k * q + (st k r c).1 ∧ b (m + k) + 1 = (st k r c).2 ∧
      ∀ i ≤ k, 0 ≤ b (m + i) := by
    intro k
    induction k with
    | zero =>
      intro m q r c h1 h2 h3
      simp only [st] at h3 ⊢
      exact ⟨by simpa using h1, by simpa using h2, fun i hi => by
        obtain rfl : i = 0 := by omega
        simp only [add_zero]; omega⟩
    | succ k ih =>
      intro m q r c h1 h2 h3
      cases c with
      | zero => simp [st] at h3
      | succ c =>
        have h2k : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [pow_succ']; ring
        have h3k : 2 ^ k * (3 * q) = 3 * (2 ^ k * q) := by ring
        have hp : a m % 2 = r % 2 := by rw [h1, h2k]; omega
        have ha1 : a (m + 1) = 2 ^ k * (3 * q) + 3 * r / 2 := by rw [ha, h1, h2k, h3k]; omega
        have hb1 : b (m + 1) + 1 = (match r % 2 with | 0 => c + 3 | _ => c : ℕ) := by
          rw [hb, hp]; cases r % 2 <;> simp <;> omega
        obtain ⟨hA, hB, hC⟩ := ih (m + 1) (3 * q) (3 * r / 2) _ ha1 hb1 h3
        refine ⟨?_, ?_, fun i hi => ?_⟩
        · rw [show m + (k + 1) = m + 1 + k by omega, hA, st, pow_succ']; ring
        · rw [show m + (k + 1) = m + 1 + k by omega]; exact hB
        · cases i with
          | zero => simp only [add_zero]; omega
          | succ i => rw [show m + (i + 1) = m + 1 + i by omega]; exact hC i (by omega)
  have hgo : ∀ m t (c : ℕ), b t + 1 = c → 0 < go 250 (2 ^ 250) (3 ^ 250) m (a t) c →
      ∀ i ≤ m * 250, 0 ≤ b (t + i) := by
    intro m
    induction m with
    | zero =>
      intro t c hc hp i hi
      obtain rfl : i = 0 := by omega
      simp [go] at hp ⊢; omega
    | succ m ih =>
      intro t c hc hp i hi
      unfold go at hp
      rcases hr : st 250 (a t % 2 ^ 250) c with ⟨r, _ | c'⟩
      · rw [hr] at hp; dsimp only at hp; omega
      · rw [hr] at hp; dsimp only at hp
        obtain ⟨hA, hB, h1⟩ := hst 250 t (a t / 2 ^ 250) (a t % 2 ^ 250) c
          (Nat.div_add_mod (a t) (2 ^ 250)).symm hc (by rw [hr]; omega)
        rw [hr] at hA hB; dsimp only at hA hB; rw [← hA] at hp
        by_cases h : i ≤ 250
        · exact h1 i h
        · simpa [show t + 250 + (i - 250) = t + i by omega] using
            ih (t + 250) (c' + 1) hB hp (i - 250) (by omega)
  have h0 : b 0 = 0 := by simp [b, E]
  have hbn : 0 ≤ b n := by simpa using hgo 400 0 1 (by omega) (by rw [ha0]; exact ok) n (by omega)
  have hsum : E n + ((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card = n := by
    simpa [E, Nat.not_even_iff_odd] using
      Finset.card_filter_add_card_filter_not (s := Finset.Ico 0 n) (fun x ↦ Even (a x))
  dsimp only [b, E] at hbn hsum; omega
