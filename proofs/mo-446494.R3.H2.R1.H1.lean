import OMAReductions.R_mo_446494_R3_H2_R1

open scoped BigOperators

namespace FourCubeDegreeThree

/-- Evaluate one row of integer Newton coefficients at a sample. -/
private def newtonEval {d : ℕ} (a : Fin 4 → Fin (d + 1) → ℤ) (i : Fin 4) (j : ℕ) : ℤ :=
  ∑ k, a i k * (j.choose k.val : ℤ)

private def residual {d : ℕ} (a : Fin 4 → Fin (d + 1) → ℤ) (j : ℕ) : ℤ :=
  (∑ i, newtonEval a i j ^ 3) - (j + 4 : ℤ)

private def row (A B : ℤ) (j : Fin 4) : ℤ :=
  if j = 0 then 1 else if j = 1 then 1 else if j = 2 then A else B

private theorem cube_mod_nine {a b : ℤ} (h : a ≡ b [ZMOD 3]) :
    a ^ 3 ≡ b ^ 3 [ZMOD 9] := by
  obtain ⟨t, ht⟩ := h.dvd
  have hb : b = a + 3 * t := by omega
  apply Int.modEq_iff_dvd.mpr
  rw [hb]
  refine ⟨t * (a ^ 2 + 3 * a * t + 3 * t ^ 2), ?_⟩
  ring

/-- Signed representative of an integer modulo 3. -/
private def digit (x : ℤ) : ℤ := (x + 1) % 3 - 1

private theorem digit_bounds (x : ℤ) : -1 ≤ digit x ∧ digit x ≤ 1 := by
  unfold digit
  omega

private theorem digit_mod_three (x : ℤ) : x ≡ digit x [ZMOD 3] := by
  apply Int.modEq_iff_dvd.mpr
  unfold digit
  omega

private theorem digit_congr {a b : ℤ} (h : a ≡ b [ZMOD 3]) : digit a = digit b := by
  unfold digit
  rw [(h.add_right 1).eq]

private theorem cube_mod_digit (x : ℤ) : x ^ 3 ≡ digit x [ZMOD 9] := by
  have h : (digit x) ^ 3 = digit x := by
    have hcases : digit x = -1 ∨ digit x = 0 ∨ digit x = 1 := by
      have := digit_bounds x
      omega
    rcases hcases with h | h | h <;> rw [h] <;> decide
  simpa only [h] using cube_mod_nine (digit_mod_three x)

private theorem target_mod {d : ℕ} {c : Fin 4 → Fin (d + 1) → ℤ} {x : ℕ} {M : ℤ}
    (h : M ∣ residual c x) : (∑ i, newtonEval c i x ^ 3) ≡ (x : ℤ) + 4 [ZMOD M] :=
  (Int.modEq_iff_dvd.mpr h).symm

private theorem sum_digits {d : ℕ} {c : Fin 4 → Fin (d + 1) → ℤ} {x : ℕ} {t : ℤ}
    (h : (9 : ℤ) ∣ residual c x) (ht : (x : ℤ) + 4 ≡ t [ZMOD 9])
    (ht₀ : -4 ≤ t) (ht₁ : t ≤ 4) : (∑ i, digit (newtonEval c i x)) = t := by
  have hs := (Int.ModEq.sum (s := Finset.univ) fun i _ => cube_mod_digit (newtonEval c i x)).symm
  have hm := ((hs.trans (target_mod h)).trans ht).dvd
  have hlo : -4 ≤ ∑ i, digit (newtonEval c i x) := by
    calc
      (-4 : ℤ) = ∑ _ : Fin 4, (-1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (digit_bounds (newtonEval c i x)).1
  have hhi : (∑ i, digit (newtonEval c i x)) ≤ 4 := by
    calc
      (∑ i, digit (newtonEval c i x)) ≤ ∑ _ : Fin 4, (1 : ℤ) :=
        Finset.sum_le_sum fun i _ => (digit_bounds (newtonEval c i x)).2
      _ = _ := by simp
  omega

private def score (s₂ s₄ s₈ : ℤ) : ℤ := s₈ - s₂ - 2 * s₄

/-- Check the nine row types after the constant and linear coefficients are forced. -/
private theorem row_certificate (A B : Fin 3) :
    let s (x : ℕ) := digit (newtonEval (d := 3) (fun _ => row A.val B.val) 0 x)
    score (s 2) (s 4) (s 8) ≤ 2 ∧
      (score (s 2) (s 4) (s 8) = 2 → s 4 ≤ 0 ∧ (s 4 = 0 → s 5 = 0)) := by
  fin_cases A <;> fin_cases B <;> decide

private def modThree (x : ℤ) : Fin 3 :=
  ⟨(x % 3).toNat, by omega⟩

private theorem modThree_spec (x : ℤ) : x ≡ ((modThree x).val : ℤ) [ZMOD 3] := by
  have h : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
  simpa only [modThree, Int.toNat_of_nonneg h] using
    (show x ≡ x % 3 [ZMOD 3] by simp [Int.ModEq])

private theorem force_divisible_at_five (c : Fin 4 → Fin 4 → ℤ)
    (h : ∀ x : Fin 10, (9 : ℤ) ∣ residual (d := 3) c x.val) (i : Fin 4) :
    (3 : ℤ) ∣ newtonEval (d := 3) c i 5 := by
  let s (x : ℕ) (i : Fin 4) := digit (newtonEval (d := 3) c i x)
  have hs₀ : (∑ i, s 0 i) = 4 := sum_digits (h 0) (by decide) (by decide) (by decide)
  have hs₁ : (∑ i, s 1 i) = -4 := sum_digits (h 1) (by decide) (by decide) (by decide)
  have hs₂ : (∑ i, s 2 i) = -3 := sum_digits (h 2) (by decide) (by decide) (by decide)
  have hs₄ : (∑ i, s 4 i) = -1 := sum_digits (h 4) (by decide) (by decide) (by decide)
  have hs₅ : (∑ i, s 5 i) = 0 := sum_digits (h 5) (by decide) (by decide) (by decide)
  have hs₈ : (∑ i, s 8 i) = 3 := sum_digits (h 8) (by decide) (by decide) (by decide)
  have h₀ (j : Fin 4) : s 0 j = 1 := by
    apply (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (g := fun _ => (1 : ℤ))
      (fun j _ => (digit_bounds (newtonEval c j 0)).2)).mp (by simpa using hs₀)
    simp
  have h₁ (j : Fin 4) : s 1 j = -1 := by
    symm
    apply (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ => (-1 : ℤ))
      (fun j _ => (digit_bounds (newtonEval c j 1)).1)).mp (by simpa using hs₁.symm)
    simp
  have hConst (j : Fin 4) : c j 0 ≡ 1 [ZMOD 3] := by
    have hd := digit_mod_three (newtonEval (d := 3) c j 0)
    change newtonEval (d := 3) c j 0 ≡ s 0 j [ZMOD 3] at hd
    rw [h₀ j] at hd
    simpa [newtonEval, Fin.sum_univ_four, Nat.choose] using hd
  have hSlope (j : Fin 4) : c j 1 ≡ 1 [ZMOD 3] := by
    have hd := digit_mod_three (newtonEval (d := 3) c j 1)
    change newtonEval (d := 3) c j 1 ≡ s 1 j [ZMOD 3] at hd
    rw [h₁ j] at hd
    have he : c j 0 + c j 1 ≡ -1 [ZMOD 3] := by
      simpa [newtonEval, Fin.sum_univ_four, Nat.choose] using hd
    have hsub := he.sub (hConst j)
    have hshift : c j 1 ≡ -2 [ZMOD 3] := by
      convert hsub using 1 <;> ring
    exact hshift.trans (by decide)
  have hRow (j : Fin 4) : score (s 2 j) (s 4 j) (s 8 j) ≤ 2 ∧
      (score (s 2 j) (s 4 j) (s 8 j) = 2 → s 4 j ≤ 0 ∧ (s 4 j = 0 → s 5 j = 0)) := by
    let A := modThree (c j 2)
    let B := modThree (c j 3)
    have hval (x : ℕ) : s x j = digit (newtonEval (d := 3) (fun _ => row A.val B.val) 0 x) := by
      apply digit_congr
      apply Int.ModEq.sum
      intro l _
      have hl : c j l ≡ row A.val B.val l [ZMOD 3] := by
        fin_cases l
        · exact hConst j
        · exact hSlope j
        · exact modThree_spec (c j 2)
        · exact modThree_spec (c j 3)
      exact hl.mul (Int.ModEq.refl (x.choose l.val : ℤ))
    simpa only [← hval] using row_certificate A B
  have hScore : (∑ j, score (s 2 j) (s 4 j) (s 8 j)) = 8 := by
    simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum, hs₂, hs₄, hs₈]
    decide
  have hEq (j : Fin 4) : score (s 2 j) (s 4 j) (s 8 j) = 2 := by
    apply (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (g := fun _ => (2 : ℤ))
      (fun j _ => (hRow j).1)).mp (by simpa using hScore)
    simp
  have h₄nonpos (j : Fin 4) : s 4 j ≤ 0 := ((hRow j).2 (hEq j)).1
  have h₅zero (j : Fin 4) (hj : s 4 j = 0) : s 5 j = 0 := ((hRow j).2 (hEq j)).2 hj
  have hi : s 5 i = 0 := by
    by_cases hi₄ : s 4 i = 0
    · exact h₅zero i hi₄
    have hi₄' : s 4 i = -1 := by
      have hbound : -1 ≤ s 4 i := (digit_bounds (newtonEval c i 4)).1
      have hnonpos := h₄nonpos i
      omega
    have hsumErase : ∑ j ∈ (Finset.univ.erase i), s 4 j = 0 := by
      have hAdd := Finset.sum_erase_add (s := Finset.univ) (s 4) (Finset.mem_univ i)
      rw [hs₄, hi₄'] at hAdd
      omega
    have hOther (j : Fin 4) (hj : j ≠ i) : s 4 j = 0 := by
      apply (Finset.sum_eq_sum_iff_of_le (s := Finset.univ.erase i) (g := fun _ => (0 : ℤ))
        (fun j _ => h₄nonpos j)).mp (by simpa using hsumErase)
      simp [hj]
    have hSingle : (∑ j, s 5 j) = s 5 i := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        exact h₅zero j (hOther j hj)
      · simp
    exact hSingle.symm.trans hs₅
  have hmod := digit_mod_three (newtonEval (d := 3) c i 5)
  change newtonEval (d := 3) c i 5 ≡ s 5 i [ZMOD 3] at hmod
  rw [hi] at hmod
  exact Int.modEq_zero_iff_dvd.mp hmod

private theorem not_exists_samples_three :
    ¬ ∃ c : Fin 4 → Fin 4 → ℤ, ∀ x : Fin 10, (3 : ℤ) ^ 3 ∣ residual (d := 3) c x.val := by
  rintro ⟨c, hc⟩
  have h₉ (x : Fin 10) : (9 : ℤ) ∣ residual (d := 3) c x.val :=
    dvd_trans (by decide : (9 : ℤ) ∣ 3 ^ 3) (hc x)
  have hSum : (27 : ℤ) ∣ ∑ i, newtonEval (d := 3) c i 5 ^ 3 := by
    apply Finset.dvd_sum
    intro i _
    simpa only [show (27 : ℤ) = 3 ^ 3 by decide] using (pow_dvd_pow_of_dvd (force_divisible_at_five c h₉ i) 3)
  have hTarget := dvd_sub hSum (hc 5)
  norm_num [FourCubeDegreeThree.residual] at hTarget

end FourCubeDegreeThree

open FourCubeDegreeThree in
theorem OMA.solution : OMA.R_mo_446494_R3_H2_R1.H1 := by
  intro d hd h3
  by_cases he : d = 3
  · subst d
    exact not_exists_samples_three
  rintro ⟨a, ha⟩
  have h₀ : (9 : ℤ) ∣ residual a 0 := dvd_trans (by decide : (9 : ℤ) ∣ 3 ^ 3) (ha 0)
  have h₃ : (9 : ℤ) ∣ residual a 3 :=
    dvd_trans (by decide : (9 : ℤ) ∣ 3 ^ 3) (ha ⟨3, by omega⟩)
  have hEval (i : Fin 4) : newtonEval a i 0 ≡ newtonEval a i 3 [ZMOD 3] := by
    apply Int.ModEq.sum
    intro j _
    apply (Int.ModEq.refl (a i j)).mul
    have hcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
      have := j.isLt
      omega
    rcases hcases with hj | hj | hj <;> rw [hj] <;> decide
  have hS := Int.ModEq.sum (s := Finset.univ) fun i _ => cube_mod_nine (hEval i)
  have hbad : (4 : ℤ) ≡ 7 [ZMOD 9] :=
    (target_mod h₀).symm.trans (hS.trans (target_mod h₃))
  exact (by decide : ¬ (4 : ℤ) ≡ 7 [ZMOD 9]) hbad
