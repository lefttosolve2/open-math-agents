import OMAReductions.R_mo_132182_R1

/-!
Proof of `H1` for `mo-132182.R1`.
-/

namespace Mo132182H1

private lemma sqDist_of_even_sum (x y z : ℝ) (a b c : ℤ) (m : ℤ) (hm : a + b + c = 2 * m) :
    ∃ i j k : ℤ, OMA.S_mo_132182.sqDist x y z i j k =
      (x - (a : ℝ)) ^ 2 + (y - (b : ℝ)) ^ 2 + (z - (c : ℝ)) ^ 2 := by
  refine ⟨-m, a - m, -c, ?_⟩
  unfold OMA.S_mo_132182.sqDist
  have h1 : (-(-m) + (a - m) : ℤ) = a := by ring
  have h2 : (-(-m) - (a - m) + (-c) : ℤ) = b := by omega
  have h3 : (-(-c) : ℤ) = c := by ring
  rw [h1, h2, h3]

private def flipCoord (t : ℝ) (n : ℤ) : ℤ :=
  if (n : ℝ) ≤ t then n + 1 else n - 1

private lemma abs_sub_flipCoord {t : ℝ} {n : ℤ} (h : |t - (n : ℝ)| ≤ 1 / 2) :
    |t - (flipCoord t n : ℝ)| = 1 - |t - (n : ℝ)| := by
  unfold flipCoord
  split_ifs with hnt
  · push_cast
    have h1 : 0 ≤ t - (n : ℝ) := sub_nonneg.mpr hnt
    have h2 : t - (n : ℝ) ≤ 1 / 2 := (abs_le.mp h).2
    rw [abs_of_nonneg h1, abs_of_nonpos (by linarith)]
    linarith
  · push_cast
    have h1 : t - (n : ℝ) < 0 := sub_neg.mpr (not_le.mp hnt)
    have h2 : -(1 / 2) ≤ t - (n : ℝ) := (abs_le.mp h).1
    rw [abs_of_neg h1, abs_of_nonneg (by linarith)]
    linarith

private lemma flipCoord_parity (t : ℝ) (n : ℤ) :
    (flipCoord t n) % 2 = (n + 1) % 2 := by
  unfold flipCoord
  split_ifs <;> omega

private lemma sq_flip_le {u v w : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ |u|) (hw : |w| ≤ |u|) :
    (1 - |u|) ^ 2 + v ^ 2 + w ^ 2 ≤ 1 := by
  have hv2 : v ^ 2 ≤ |u| ^ 2 := by nlinarith [sq_abs v, abs_nonneg u]
  have hw2 : w ^ 2 ≤ |u| ^ 2 := by nlinarith [sq_abs w, abs_nonneg u]
  have hu0 : 0 ≤ |u| := abs_nonneg u
  nlinarith

end Mo132182H1

theorem OMA.solution : OMA.R_mo_132182_R1.H1 := by
  refine ⟨by norm_num, fun x y z => ?_⟩
  set a := round x
  set b := round y
  set c := round z
  have ha : |x - (a : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hb : |y - (b : ℝ)| ≤ 1 / 2 := abs_sub_round y
  have hc : |z - (c : ℝ)| ≤ 1 / 2 := abs_sub_round z
  by_cases heven : (a + b + c) % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, a + b + c = 2 * m := ⟨(a + b + c) / 2, by omega⟩
    obtain ⟨i, j, k, hsq⟩ := Mo132182H1.sqDist_of_even_sum x y z a b c m hm
    refine ⟨i, j, k, ?_⟩
    rw [hsq]
    have h1 : (x - (a : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ha]
    have h2 : (y - (b : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hb]
    have h3 : (z - (c : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hc]
    linarith
  · have hodd : (a + b + c) % 2 = 1 := by omega
    rcases le_total |y - (b : ℝ)| |x - (a : ℝ)| with hba | hab
    · rcases le_total |z - (c : ℝ)| |x - (a : ℝ)| with hca | hac
      · let a' := Mo132182H1.flipCoord x a
        have hm : ∃ m : ℤ, a' + b + c = 2 * m := by
          have hp := Mo132182H1.flipCoord_parity x a
          exact ⟨(a' + b + c) / 2, by omega⟩
        obtain ⟨m, hm⟩ := hm
        obtain ⟨i, j, k, hsq⟩ := Mo132182H1.sqDist_of_even_sum x y z a' b c m hm
        refine ⟨i, j, k, ?_⟩
        rw [hsq, ← sq_abs (x - (a' : ℝ)), Mo132182H1.abs_sub_flipCoord ha]
        simpa using Mo132182H1.sq_flip_le ha hba hca
      · let c' := Mo132182H1.flipCoord z c
        have hm : ∃ m : ℤ, a + b + c' = 2 * m := by
          have hp := Mo132182H1.flipCoord_parity z c
          exact ⟨(a + b + c') / 2, by omega⟩
        obtain ⟨m, hm⟩ := hm
        obtain ⟨i, j, k, hsq⟩ := Mo132182H1.sqDist_of_even_sum x y z a b c' m hm
        refine ⟨i, j, k, ?_⟩
        rw [hsq, ← sq_abs (z - (c' : ℝ)), Mo132182H1.abs_sub_flipCoord hc]
        have hbc : |y - (b : ℝ)| ≤ |z - (c : ℝ)| := hba.trans hac
        have := Mo132182H1.sq_flip_le hc hac hbc
        linarith
    · rcases le_total |z - (c : ℝ)| |y - (b : ℝ)| with hcb | hbc
      · let b' := Mo132182H1.flipCoord y b
        have hm : ∃ m : ℤ, a + b' + c = 2 * m := by
          have hp := Mo132182H1.flipCoord_parity y b
          exact ⟨(a + b' + c) / 2, by omega⟩
        obtain ⟨m, hm⟩ := hm
        obtain ⟨i, j, k, hsq⟩ := Mo132182H1.sqDist_of_even_sum x y z a b' c m hm
        refine ⟨i, j, k, ?_⟩
        rw [hsq, ← sq_abs (y - (b' : ℝ)), Mo132182H1.abs_sub_flipCoord hb]
        have := Mo132182H1.sq_flip_le hb hab hcb
        linarith
      · let c' := Mo132182H1.flipCoord z c
        have hm : ∃ m : ℤ, a + b + c' = 2 * m := by
          have hp := Mo132182H1.flipCoord_parity z c
          exact ⟨(a + b + c') / 2, by omega⟩
        obtain ⟨m, hm⟩ := hm
        obtain ⟨i, j, k, hsq⟩ := Mo132182H1.sqDist_of_even_sum x y z a b c' m hm
        refine ⟨i, j, k, ?_⟩
        rw [hsq, ← sq_abs (z - (c' : ℝ)), Mo132182H1.abs_sub_flipCoord hc]
        have hac : |x - (a : ℝ)| ≤ |z - (c : ℝ)| := hab.trans hbc
        have := Mo132182H1.sq_flip_le hc hac hbc
        linarith
