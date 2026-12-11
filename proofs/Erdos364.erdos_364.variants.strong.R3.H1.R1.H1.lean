import OMAReductions.R_Erdos364_erdos_364_variants_strong_R3_H1_R1

/-! The square approximant uses the polynomial identity in romson11's reduction.
The error is at most the approximant's square root, so no other square is closer. -/
namespace Erdos364SquareSeparation

private theorem cast_dist (a b : ℕ) : (Nat.dist a b : ℤ) = |(a : ℤ) - b| := by
  rcases le_total a b with hab | hba
  · have h : (a : ℤ) ≤ b := by exact_mod_cast hab
    rw [Nat.dist_eq_sub_of_le hab, Int.ofNat_sub hab, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · have h : (b : ℤ) ≤ a := by exact_mod_cast hba
    rw [Nat.dist_eq_sub_of_le_right hba, Int.ofNat_sub hba, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem square_gap (f e w : ℤ) (hf : 0 ≤ f) (he : 0 ≤ e)
    (hef : e ≤ f) (hw : 0 ≤ w) : e ≤ |(f ^ 2 + e) - w ^ 2| := by
  by_cases h : w ≤ f
  · have hwf : w ^ 2 ≤ f ^ 2 := by gcongr
    have hdiff : 0 ≤ f ^ 2 + e - w ^ 2 := by linarith
    rw [abs_of_nonneg hdiff]
    linarith
  · have hstep : f + 1 ≤ w := by omega
    have hwf : (f + 1) ^ 2 ≤ w ^ 2 := by gcongr
    have hdiff : f ^ 2 + e - w ^ 2 ≤ 0 := by nlinarith only [hwf, hef, hf]
    rw [abs_of_nonpos hdiff]
    nlinarith only [hwf, hef]

theorem exact_bound : OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R1.H1 := by
  intro s v q d r hv hd hratio hne hclose
  let S : ℤ := s
  let V : ℤ := v
  let Q : ℤ := q
  let D : ℤ := d
  let R : ℤ := r
  let T := D ^ 2 * S
  let E := V ^ 2 * (T - R ^ 2) ^ 2 * (4 * T - R ^ 2)
  let F := V * R * (3 * T - R ^ 2)
  let N := 4 * V ^ 2 * T ^ 3
  have hD : 0 < D := by
    change 0 < (d : ℤ)
    exact_mod_cast hd
  have hT : 0 ≤ T := by dsimp [T, D, S]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ht : R ^ 2 ≤ 2 * T := by
    dsimp only [R, T, D, S]
    exact_mod_cast hratio
  have hdif : T - R ^ 2 ≠ 0 := by
    apply sub_ne_zero.mpr
    dsimp only [T, R, D, S]
    exact_mod_cast hne.symm
  have hunit : 1 ≤ (T - R ^ 2) ^ 2 := by
    rw [one_le_sq_iff_one_le_abs]
    by_cases h : 0 ≤ T - R ^ 2
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_nonpos (by omega : T - R ^ 2 ≤ 0)]
      omega
  have hs : 4 * V * (T - R ^ 2) ^ 2 ≤ R := by
    have h : 4 * (v : ℤ) * (Nat.dist (d ^ 2 * s) (r ^ 2) : ℤ) ^ 2 ≤ (r : ℤ) := by
      exact_mod_cast hclose
    rw [cast_dist, sq_abs] at h
    push_cast at h
    exact h
  have hfour : 2 * T ≤ 4 * T - R ^ 2 := by linarith
  have hthree : T ≤ 3 * T - R ^ 2 := by linarith
  have hlow : 2 * V ^ 2 * T ≤ E := by
    calc
      2 * V ^ 2 * T = V ^ 2 * 1 * (2 * T) := by ring
      _ ≤ E := by dsimp only [E]; gcongr
  have hf : 0 ≤ F := by
    exact mul_nonneg (mul_nonneg hV hR) (hT.trans hthree)
  have he : 0 ≤ E := (by positivity : 0 ≤ 2 * V ^ 2 * T).trans hlow
  have hupper : E ≤ F := by
    calc
      E ≤ V ^ 2 * (T - R ^ 2) ^ 2 * (4 * T) := by
        dsimp only [E]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)
      _ = (4 * V * (T - R ^ 2) ^ 2) * (V * T) := by ring
      _ ≤ R * (V * T) := mul_le_mul_of_nonneg_right hs (mul_nonneg hV hT)
      _ = V * R * T := by ring
      _ ≤ F := mul_le_mul_of_nonneg_left hthree (mul_nonneg hV hR)
  have hn : N = F ^ 2 + E := by dsimp only [N, F, E]; ring
  have hscaled : |N - (2 * D ^ 3 * Q) ^ 2| =
      (4 * D ^ 6) * |S ^ 3 * V ^ 2 - Q ^ 2| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ 4 * D ^ 6), ← abs_mul]
    congr 1
    dsimp only [N, T]
    ring
  have hsep := square_gap F E (2 * D ^ 3 * Q) hf he hupper (by dsimp only [Q]; positivity)
  rw [← hn, hscaled] at hsep
  have hpos : 0 < 2 * D ^ 2 := by positivity
  have hresult : V ^ 2 * S ≤ 2 * D ^ 4 * |S ^ 3 * V ^ 2 - Q ^ 2| := by
    apply le_of_mul_le_mul_left _ hpos
    calc
      2 * D ^ 2 * (V ^ 2 * S) = 2 * V ^ 2 * T := by dsimp only [T]; ring
      _ ≤ E := hlow
      _ ≤ (4 * D ^ 6) * |S ^ 3 * V ^ 2 - Q ^ 2| := hsep
      _ = 2 * D ^ 2 * (2 * D ^ 4 * |S ^ 3 * V ^ 2 - Q ^ 2|) := by ring
  dsimp only [V, S, D, Q] at hresult
  have hcast : (Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) : ℤ) =
      |(s : ℤ) ^ 3 * (v : ℤ) ^ 2 - (q : ℤ) ^ 2| := by
    rw [cast_dist]
    push_cast <;> rfl
  rw [← hcast] at hresult
  exact_mod_cast hresult

end Erdos364SquareSeparation

theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R1.H1 := by
  exact Erdos364SquareSeparation.exact_bound
