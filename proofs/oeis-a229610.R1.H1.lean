import OMAReductions.R_oeis_a229610_R1

open OMA.S_oeis_a229610 OMA.R_oeis_a229610_R1

private theorem smallSteps : step 2 = 7 ∧ step 3 = 11 ∧ step 5 = 17 := by
  have next {p q : ℕ} (hq : q.Prime) (hlt : 3*p < q)
      (gap : ∀ n : ℕ, n.Prime → 3*p < n → n < q → False) : step p = q := by
    obtain ⟨hprime, hgt⟩ := step_mem p
    exact le_antisymm (step_upper hq hlt) (le_of_not_gt (gap _ hprime hgt))
  refine ⟨next (by decide) (by decide) ?_, next (by decide) (by decide) ?_,
    next (by decide) (by decide) ?_⟩ <;>
    intro n hn hl hu <;> norm_num at hl <;> interval_cases n <;> norm_num at hn

-- From the third entry on, all three earlier rows exceed 13.
private theorem smallOrbit {s p : ℕ} (hs : 2 ≤ s) (hp : p ≤ 13) :
    (∀ k : ℕ, p ≠ step^[k] s) ↔ p ≠ s ∧ p ≠ step s := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ k
    have mono : Monotone (fun j : ℕ ↦ step^[j] s) := by
      apply monotone_nat_of_le_succ
      intro j
      rw [Function.iterate_succ_apply']
      have := (step_mem (step^[j] s)).2
      omega
    rcases k with _ | _ | k
    · exact h0
    · exact h1
    · have hb : step (step s) ≤ step^[k+1+1] s := mono (show 2 ≤ k+1+1 by omega)
      have h := (step_mem s).2
      have h' := (step_mem (step s)).2
      omega

private def fresh (ss : List ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, p ≠ step^[k] s

private theorem addStart {r q : ℕ} {ss : List ℕ} (hs : starts r = ss)
    (hq : fresh ss q) (hmin : ∀ p < q, ¬fresh ss p) : starts (r+1) = ss ++ [q] := by
  have least : IsLeast {p | fresh ss p} q := ⟨hq, fun p hp ↦
    le_of_not_gt (fun h ↦ hmin p h hp)⟩
  rw [starts, hs]
  exact congrArg (fun n ↦ ss ++ [n]) least.csInf_eq

private theorem firstStarts : start 0 = 2 ∧ start 1 = 3 ∧ start 2 = 5 ∧ start 3 = 13 := by
  obtain ⟨s2, s3, s5⟩ := smallSteps
  have h₀ : starts 0 = [] := rfl
  have h₁ : starts 1 = [2] := by
    apply addStart h₀
    · norm_num [fresh]
    · intro p hp h
      exact (not_lt_of_ge h.1.two_le) hp
  have h₂ : starts 2 = [2, 3] := by
    apply addStart h₁
    · norm_num [fresh, smallOrbit (s := 2) (by decide) (by decide : 3 ≤ 13), s2]
    · intro p hp
      interval_cases p <;> norm_num [fresh, smallOrbit, s2]
  have h₃ : starts 3 = [2, 3, 5] := by
    apply addStart h₂
    · norm_num [fresh, smallOrbit, s2, s3]
    · intro p hp
      interval_cases p <;> norm_num [fresh, smallOrbit, s2, s3]
  have h₄ : starts 4 = [2, 3, 5, 13] := by
    apply addStart h₃
    · norm_num [fresh, smallOrbit, s2, s3, s5]
    · intro p hp
      interval_cases p <;> norm_num [fresh, smallOrbit, s2, s3, s5]
  simp [start, h₁, h₂, h₃, h₄]

-- Each divisor certifies that the current candidate may be skipped.
private def skipComposite (a : ℕ) : List ℕ → ℕ
  | [] => a
  | d :: ds => if 1 < d ∧ d < a ∧ a % d = 0 then skipComposite (a+1) ds else a

private theorem skip_le {q : ℕ} (hq : q.Prime) (ds : List ℕ) (a : ℕ) (ha : a ≤ q) :
    skipComposite a ds ≤ q := by
  induction ds generalizing a with
  | nil => exact ha
  | cons d ds ih =>
    rw [skipComposite]
    split
    · rename_i h
      have hne : a ≠ q := by
        rintro rfl
        exact Nat.not_prime_of_dvd_of_ne (Nat.dvd_of_mod_eq_zero h.2.2) (by omega)
          (by omega) hq
      exact ih _ (by omega)
    · exact ha

private def pathBound (a : ℕ) : List (List ℕ) → ℕ
  | [] => a
  | ds :: rest => pathBound (skipComposite (3*a+1) ds) rest

private theorem path_le (r k a : ℕ) (cert : List (List ℕ)) (ha : a ≤ T r k) :
    pathBound a cert ≤ T r (k + cert.length) := by
  induction cert generalizing k a with
  | nil => exact ha
  | cons ds rest ih =>
    have h := step_mem (T r k)
    have hs : skipComposite (3*a+1) ds ≤ T r (k+1) := by
      rw [succ_eq]
      exact skip_le h.1 ds _ (by omega)
    simpa only [pathBound, List.length_cons, Nat.succ_add, Nat.add_succ] using ih (k+1) _ hs

private def cert0 : List (List ℕ) :=
  [[],
   [2],
   [2],
   [2, 5, 2, 7, 2, 3, 2, 13, 2],
   [2, 11, 2],
   [2, 43, 2, 7, 2, 3, 2],
   [2, 7, 2, 5, 2, 3, 2],
   [2],
   [2, 23, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 73, 2, 3, 2, 109, 2],
   [2, 13, 2, 103, 2, 3, 2, 5, 2, 271, 2, 3, 2, 179, 2],
   [2, 23, 2, 79, 2, 3, 2, 41, 2, 13, 2, 3, 2],
   [2],
   [2, 5, 2, 7, 2, 3, 2],
   [2, 5, 2, 79, 2, 3, 2],
   [2, 5, 2, 17, 2, 3, 2, 47, 2, 7, 2, 3, 2, 673, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 83, 2, 23, 2, 3, 2, 5, 2, 709, 2, 3, 2, 7, 2]]

private def cert1 : List (List ℕ) :=
  [[2],
   [2, 5, 2],
   [2],
   [2, 11, 2, 7, 2, 3, 2],
   [2, 7, 2, 5, 2, 3, 2],
   [2, 47, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2],
   [2],
   [2, 5, 2],
   [2, 37, 2, 5, 2, 3, 2],
   [2, 7, 2, 13, 2, 3, 2, 5, 2, 137, 2, 3, 2, 29, 2, 7, 2, 3, 2],
   [2, 7, 2, 5, 2, 3, 2],
   [2],
   [2],
   [2, 43, 2],
   [2, 5, 2, 7, 2, 3, 2, 13, 2]]

private def cert2 : List (List ℕ) :=
  [[2],
   [2],
   [2, 7, 2],
   [2],
   [2, 5, 2, 7, 2, 3, 2],
   [2, 5, 2],
   [2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2, 31, 2, 7, 2, 3, 2],
   [2, 7, 2, 5, 2, 3, 2, 19, 2],
   [2, 5, 2, 7, 2, 3, 2, 13, 2, 17, 2, 3, 2, 151, 2],
   [2, 13, 2, 173, 2, 3, 2, 5, 2, 19, 2, 3, 2, 127, 2, 17, 2, 3, 2, 7, 2],
   [2, 19, 2],
   [2, 5, 2, 31, 2, 3, 2],
   [2, 5, 2],
   [2, 17, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2],
   [2, 13, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2],
   [2, 23, 2, 5, 2, 3, 2]]

private def cert3 : List (List ℕ) :=
  [[2],
   [2, 5, 2],
   [2],
   [2],
   [2, 5, 2],
   [2, 11, 2, 5, 2, 3, 2, 97, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2],
   [2, 5, 2],
   [2, 11, 2, 5, 2, 3, 2, 89, 2, 7, 2, 3, 2, 5, 2, 139, 2, 3, 2, 17, 2],
   [2, 43, 2, 59, 2, 3, 2, 467, 2, 23, 2, 3, 2],
   [2],
   [2, 5, 2, 23, 2, 3, 2, 61, 2, 11, 2, 3, 2],
   [2, 13, 2, 5, 2, 3, 2],
   [2, 7, 2, 53, 2, 3, 2, 5, 2, 2281, 2, 3, 2, 227, 2, 7, 2, 3, 2],
   [2, 7, 2, 5, 2, 3, 2, 613, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 103, 2, 71, 2, 3, 2, 571, 2, 181, 2, 3, 2, 19, 2, 5, 2, 3, 2]]

theorem OMA.solution : OMA.R_oeis_a229610_R1.H1 := by
  obtain ⟨s₀, s₁, s₂, s₃⟩ := firstStarts
  intro i
  fin_cases i
  · have hb : 39975553 ≤ T 0 15 := path_le 0 0 2 cert0 (le_of_eq s₀.symm)
    change (0.928655 : ℝ) ≤ (T 0 22 : ℝ) / 3^23
    apply le_trans _ (ratio_mono 0 (show 15 ≤ 22 by decide))
    calc (0.928655 : ℝ) ≤ 39975553 / 3^(15+1) := by norm_num
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  · have hb : 62290633 ≤ T 1 15 := path_le 1 0 3 cert1 (le_of_eq s₁.symm)
    change (1.447047 : ℝ) ≤ (T 1 22 : ℝ) / 3^23
    apply le_trans _ (ratio_mono 1 (show 15 ≤ 22 by decide))
    calc (1.447047 : ℝ) ≤ 62290633 / 3^(15+1) := by norm_num
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  · have hb : 263221229 ≤ T 2 16 := path_le 2 0 5 cert2 (le_of_eq s₂.symm)
    change (2.038260 : ℝ) ≤ (T 2 22 : ℝ) / 3^23
    apply le_trans _ (ratio_mono 2 (show 16 ≤ 22 by decide))
    calc (2.038260 : ℝ) ≤ 263221229 / 3^(16+1) := by norm_num
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  · have hb : 68204249 ≤ T 3 14 := path_le 3 0 13 cert3 (le_of_eq s₃.symm)
    change (4.753271 : ℝ) ≤ (T 3 22 : ℝ) / 3^23
    apply le_trans _ (ratio_mono 3 (show 14 ≤ 22 by decide))
    calc (4.753271 : ℝ) ≤ 68204249 / 3^(14+1) := by norm_num
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
