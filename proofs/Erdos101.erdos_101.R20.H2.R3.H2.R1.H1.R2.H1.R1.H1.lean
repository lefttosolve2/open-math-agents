import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2_H1_R1
import Mathlib

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2_H1_R1.H1 := by
  classical
  intro n P a ε hε
  obtain ⟨ρ, hρ0, hρε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
  have hr_ex : ∀ i : Fin n, ∃ r : ℚ, a i - (ρ : ℝ) < (r : ℝ) ∧ (r : ℝ) < a i + (ρ : ℝ) := by
    intro i
    exact exists_rat_btwn (by linarith)
  choose r hr_lo hr_hi using hr_ex
  let L : List (MvPolynomial (Fin n) ℚ) := P.toList
  let k : ℕ := L.length
  let m : ℕ := n + n + k
  let j : Fin n → Fin m := fun i => ⟨i.1, by omega⟩
  let idxS : Fin n → Fin m := fun i => ⟨n + i.1, by omega⟩
  let idxT : Fin k → Fin m := fun l => ⟨n + n + l.1, by omega⟩
  let gLoc : Fin n → MvPolynomial (Fin m) ℚ := fun i =>
    X (idxS i) ^ 2 * (C (ρ ^ 2) - (X (j i) - C (r i)) ^ 2) - 1
  let gSign : Fin k → MvPolynomial (Fin m) ℚ := fun l =>
    if MvPolynomial.aeval a (L.get l) = 0 then MvPolynomial.rename j (L.get l)
    else if 0 < MvPolynomial.aeval a (L.get l) then X (idxT l) ^ 2 * MvPolynomial.rename j (L.get l) - 1
    else X (idxT l) ^ 2 * MvPolynomial.rename j (L.get l) + 1
  let q : MvPolynomial (Fin m) ℚ :=
    (∑ i : Fin n, gLoc i ^ 2) + (∑ l : Fin k, gSign l ^ 2)
  refine ⟨m, q, j, ?_, ?_⟩
  · let u : Fin m → ℝ := fun x =>
      if h1 : x.1 < n then a ⟨x.1, h1⟩
      else if h2 : x.1 < n + n then
        (Real.sqrt ((ρ : ℝ) ^ 2 - (a ⟨x.1 - n, by omega⟩ - (r ⟨x.1 - n, by omega⟩ : ℝ)) ^ 2))⁻¹
      else
        let l : Fin k := ⟨x.1 - (n + n), by omega⟩
        let v := MvPolynomial.aeval a (L.get l)
        if v = 0 then 0
        else if 0 < v then (Real.sqrt v)⁻¹
        else (Real.sqrt (-v))⁻¹
    have huj : u ∘ j = a := by
      funext i
      simp [u, j, i.2]
    have huS : ∀ i : Fin n,
        u (idxS i) = (Real.sqrt ((ρ : ℝ) ^ 2 - (a i - (r i : ℝ)) ^ 2))⁻¹ := by
      intro i
      have h1 : ¬ (n + i.1 < n) := by omega
      have h2 : n + i.1 < n + n := by omega
      simp [u, idxS, h1, h2]
    have huT : ∀ l : Fin k,
        u (idxT l) =
          if MvPolynomial.aeval a (L.get l) = 0 then 0
          else if 0 < MvPolynomial.aeval a (L.get l) then (Real.sqrt (MvPolynomial.aeval a (L.get l)))⁻¹
          else (Real.sqrt (-(MvPolynomial.aeval a (L.get l))))⁻¹ := by
      intro l
      have h1 : ¬ (n + n + l.1 < n) := by omega
      have h2 : ¬ (n + n + l.1 < n + n) := by omega
      simp [u, idxT, h1, h2]
    refine ⟨u, ?_⟩
    have hloc0 : ∀ i : Fin n, MvPolynomial.aeval u (gLoc i) = 0 := by
      intro i
      have hd : 0 < (ρ : ℝ) ^ 2 - (a i - (r i : ℝ)) ^ 2 := by
        have hlt : |a i - (r i : ℝ)| < (ρ : ℝ) := abs_lt.mpr ⟨by linarith [hr_hi i], by linarith [hr_lo i]⟩
        nlinarith [sq_abs (a i - (r i : ℝ)), abs_nonneg (a i - (r i : ℝ))]
      have hsq : ((Real.sqrt ((ρ : ℝ) ^ 2 - (a i - (r i : ℝ)) ^ 2))⁻¹) ^ 2 *
          ((ρ : ℝ) ^ 2 - (a i - (r i : ℝ)) ^ 2) = 1 := by
        rw [inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
      have huji : u (j i) = a i := by simpa using congrFun huj i
      dsimp only [gLoc]
      simp only [map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C, eq_ratCast, Rat.cast_pow,
        huji, huS i]
      linarith
    have hsign0 : ∀ l : Fin k, MvPolynomial.aeval u (gSign l) = 0 := by
      intro l
      set v := MvPolynomial.aeval a (L.get l) with hv_def
      have hren : MvPolynomial.aeval u (MvPolynomial.rename j (L.get l)) = v := by
        rw [MvPolynomial.aeval_rename, huj]
      dsimp only [gSign]
      rw [← hv_def]
      by_cases h0 : v = 0
      · rw [if_pos h0, hren, h0]
      · by_cases hpos : 0 < v
        · rw [if_neg h0, if_pos hpos]
          have hsq : ((Real.sqrt v)⁻¹) ^ 2 * v = 1 := by
            rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
          have huTl : u (idxT l) = (Real.sqrt v)⁻¹ := by
            rw [huT l, ← hv_def, if_neg h0, if_pos hpos]
          simp only [map_sub, map_mul, map_pow, map_one, aeval_X, huTl, hren]
          linarith
        · rw [if_neg h0, if_neg hpos]
          have hneg : 0 < -v := by
            have : v < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
            linarith
          have hsq : ((Real.sqrt (-v))⁻¹) ^ 2 * v = -1 := by
            rw [inv_pow, Real.sq_sqrt hneg.le]
            field_simp [h0]
          have huTl : u (idxT l) = (Real.sqrt (-v))⁻¹ := by
            rw [huT l, ← hv_def, if_neg h0, if_neg hpos]
          simp only [map_add, map_mul, map_pow, map_one, aeval_X, huTl, hren]
          linarith
    simp [q, map_add, map_sum, hloc0, hsign0]
  · intro u hu
    have hq : (∑ i : Fin n, (MvPolynomial.aeval u (gLoc i)) ^ 2) +
        (∑ l : Fin k, (MvPolynomial.aeval u (gSign l)) ^ 2) = 0 := by
      simpa [q, map_add, map_sum] using hu
    have hs1 : 0 ≤ ∑ i : Fin n, (MvPolynomial.aeval u (gLoc i)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hs2 : 0 ≤ ∑ l : Fin k, (MvPolynomial.aeval u (gSign l)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsum1 : ∑ i : Fin n, (MvPolynomial.aeval u (gLoc i)) ^ 2 = 0 := by linarith
    have hsum2 : ∑ l : Fin k, (MvPolynomial.aeval u (gSign l)) ^ 2 = 0 := by linarith
    have hloc_zero : ∀ i : Fin n, MvPolynomial.aeval u (gLoc i) = 0 := by
      intro i
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum1 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq
    have hsign_zero : ∀ l : Fin k, MvPolynomial.aeval u (gSign l) = 0 := by
      intro l
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum2 l (Finset.mem_univ l)
      exact sq_eq_zero_iff.mp hsq
    constructor
    · intro i
      have hi := hloc_zero i
      simp only [gLoc, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C, eq_ratCast,
        Rat.cast_pow, sub_eq_zero] at hi
      have hpos : 0 < (ρ : ℝ) ^ 2 - (u (j i) - (r i : ℝ)) ^ 2 := by
        by_contra hle
        push Not at hle
        have : (u (idxS i)) ^ 2 * ((ρ : ℝ) ^ 2 - (u (j i) - (r i : ℝ)) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
        linarith
      have habs1 : |u (j i) - (r i : ℝ)| < (ρ : ℝ) := by
        rw [abs_lt]
        constructor <;> nlinarith
      have habs2 : |a i - (r i : ℝ)| < (ρ : ℝ) :=
        abs_lt.mpr ⟨by linarith [hr_hi i], by linarith [hr_lo i]⟩
      have htri : |u (j i) - a i| ≤ |u (j i) - (r i : ℝ)| + |a i - (r i : ℝ)| := by
        have : u (j i) - a i = (u (j i) - (r i : ℝ)) - (a i - (r i : ℝ)) := by ring
        rw [this]
        exact abs_sub _ _
      linarith
    · intro p hp
      have hpL : p ∈ L := Finset.mem_toList.mpr hp
      obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hpL
      have hl := hsign_zero l
      set v := MvPolynomial.aeval a (L.get l) with hv_def
      have hren : MvPolynomial.aeval u (MvPolynomial.rename j (L.get l)) =
          MvPolynomial.aeval (u ∘ j) (L.get l) := MvPolynomial.aeval_rename j u (L.get l)
      dsimp only [gSign] at hl
      rw [← hv_def] at hl
      by_cases h0 : v = 0
      · rw [if_pos h0, hren] at hl
        rw [hl, h0]
      · by_cases hpos : 0 < v
        · rw [if_neg h0, if_pos hpos] at hl
          simp only [map_sub, map_mul, map_pow, map_one, aeval_X, hren, sub_eq_zero] at hl
          have hupos : 0 < MvPolynomial.aeval (u ∘ j) (L.get l) := by
            by_contra hle
            push Not at hle
            have : (u (idxT l)) ^ 2 * MvPolynomial.aeval (u ∘ j) (L.get l) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
            linarith
          rw [sign_pos hupos, sign_pos hpos]
        · have hvneg : v < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
          rw [if_neg h0, if_neg hpos] at hl
          simp only [map_add, map_mul, map_pow, map_one, aeval_X, hren] at hl
          have huneg : MvPolynomial.aeval (u ∘ j) (L.get l) < 0 := by
            by_contra hge
            push Not at hge
            have : 0 ≤ (u (idxT l)) ^ 2 * MvPolynomial.aeval (u ∘ j) (L.get l) :=
              mul_nonneg (sq_nonneg _) hge
            linarith
          rw [sign_neg huneg, sign_neg hvneg]
