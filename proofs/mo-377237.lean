import OMAStatements.S_mo_377237
import Mathlib

namespace OMA.MO377237Proof

open Polynomial OMA.S_mo_377237

/-- A monic cubic polynomial over `ℤ` with no integer roots is irreducible in `ℤ[X]`. -/
private lemma irreducible_cubic_int {P : ℤ[X]} (hmon : P.Monic) (hdeg : P.natDegree = 3)
    (hno : ∀ k : ℤ, P.eval k ≠ 0) : Irreducible P := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro f g hfg
    have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hfg, hmon.leadingCoeff]
    have hf0 : f ≠ 0 := by rintro rfl; simp at hlc
    have hg0 : g ≠ 0 := by rintro rfl; simp at hlc
    have hfu : IsUnit f.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, hlc⟩
    have hgu : IsUnit g.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨f.leadingCoeff, mul_comm f.leadingCoeff g.leadingCoeff ▸ hlc⟩
    have hsum : f.natDegree + g.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
    have no_linear : ∀ q : ℤ[X], IsUnit q.leadingCoeff → q.natDegree = 1 → q ∣ P → False := by
      intro q hqu hq1 hqdvd
      have hqlc : q.leadingCoeff = 1 ∨ q.leadingCoeff = -1 := Int.isUnit_iff.mp hqu
      have hqeq : q = C q.leadingCoeff * X + C (q.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C, Polynomial.coeff_C]
          simp [Polynomial.leadingCoeff, hq1]
        · have hlt : q.natDegree < n + 2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_add,
            Polynomial.coeff_mul_X, Polynomial.coeff_C, Polynomial.coeff_C]
          simp
      set k : ℤ := -(q.leadingCoeff * q.coeff 0)
      have hqroot : q.eval k = 0 := by
        rw [hqeq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, k]
        rcases hqlc with h | h <;> rw [h] <;> ring
      rcases hqdvd with ⟨r, rfl⟩
      exact hno k (by simp [hqroot])
    by_cases hfdeg : f.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hfdeg]
      have : f.coeff 0 = f.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hfdeg]
      rw [this]
      exact hfu.map Polynomial.C
    · by_cases hgdeg : g.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hgdeg]
        have : g.coeff 0 = g.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hgdeg]
        rw [this]
        exact hgu.map Polynomial.C
      · exfalso
        have h1 : f.natDegree = 1 ∨ g.natDegree = 1 := by omega
        rcases h1 with hf1 | hg1
        · exact no_linear f hfu hf1 ⟨g, hfg⟩
        · exact no_linear g hgu hg1 ⟨f, by rw [hfg, mul_comm]⟩

/-- For even `a` and odd `b, c`, the cubic `X^3 - a X^2 + b X - c` has no integer roots. -/
private lemma cubic_no_int_root {a b c : ℤ} (ha : Even a) (hb : Odd b) (hc : Odd c) :
    ∀ k : ℤ, (X ^ 3 - C a * X ^ 2 + C b * X - C c : ℤ[X]).eval k ≠ 0 := by
  intro k hev
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X] at hev
  rcases ha with ⟨a', rfl⟩
  rcases hb with ⟨b', rfl⟩
  rcases hc with ⟨c', rfl⟩
  have hmod : (k ^ 3 - (a' + a') * k ^ 2 + (2 * b' + 1) * k - (2 * c' + 1)) % 2 = 0 := by
    rw [hev]; simp
  have hkk : k ^ 3 + k = k * (k ^ 2 + 1) := by ring
  have heven_kk : 2 ∣ k ^ 3 + k := by
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine ⟨t * (4 * t ^ 2 + 1), ?_⟩; ring
    · refine ⟨(2 * t + 1) * (2 * t ^ 2 + 2 * t + 1), ?_⟩; ring
  rcases heven_kk with ⟨m, hm⟩
  have hrew : k ^ 3 - (a' + a') * k ^ 2 + (2 * b' + 1) * k - (2 * c' + 1) =
      2 * (m - a' * k ^ 2 + b' * k - c') - 1 := by linarith
  omega

/-- The cubic `X^3 - a X^2 + b X - c` is monic of degree 3. -/
private lemma cubic_monic_deg (a b c : ℤ) :
    (X ^ 3 - C a * X ^ 2 + C b * X - C c : ℤ[X]).Monic ∧
      (X ^ 3 - C a * X ^ 2 + C b * X - C c : ℤ[X]).natDegree = 3 := by
  have h1 : (C a * X ^ 2 - C b * X + C c : ℤ[X]).natDegree < (X ^ 3 : ℤ[X]).natDegree := by
    have hdeg3 : (X ^ 3 : ℤ[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    rw [hdeg3]
    calc (C a * X ^ 2 - C b * X + C c : ℤ[X]).natDegree
        ≤ max (C a * X ^ 2 - C b * X : ℤ[X]).natDegree (C c : ℤ[X]).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ max (max (C a * X ^ 2 : ℤ[X]).natDegree (C b * X : ℤ[X]).natDegree) 0 := by
          gcongr
          · exact Polynomial.natDegree_sub_le _ _
          · simp
      _ ≤ max (max 2 1) 0 := by
          gcongr
          · exact (Polynomial.natDegree_C_mul_le a (X ^ 2)).trans (by simp)
          · exact (Polynomial.natDegree_C_mul_le b X).trans (by simp)
      _ < 3 := by norm_num
  have hrew : (X ^ 3 - C a * X ^ 2 + C b * X - C c : ℤ[X]) =
      X ^ 3 - (C a * X ^ 2 - C b * X + C c) := by ring
  rw [hrew]
  refine ⟨?_, ?_⟩
  · exact (Polynomial.monic_X_pow 3).sub_of_left (Polynomial.degree_lt_degree h1)
  · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

/-- Any point `z₀` in the open unit disk with `z₀.im ≠ 0` can be approximated arbitrarily closely
by a nontrivial conjugate of a cubic Pisot number. -/
private lemma exists_pisotConjugate_near {z₀ : ℂ} (hz₀_norm : ‖z₀‖ < 1) (hz₀_im_ne : z₀.im ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ z ∈ pisotConjugates, ‖z - z₀‖ < ε := by
  set u₀ : ℝ := z₀.re
  set v₀ : ℝ := z₀.im
  set p₀ : ℝ := u₀ ^ 2 + v₀ ^ 2
  set s₀ : ℝ := 2 * u₀
  have hp₀_eq : p₀ = ‖z₀‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hp₀_pos : 0 < p₀ := by positivity
  have hp₀_lt1 : p₀ < 1 := by
    rw [hp₀_eq]
    nlinarith only [hz₀_norm, norm_nonneg z₀]
  have hs₀_abs : |s₀| < 2 := by
    have hu₀_sq : u₀ ^ 2 < 1 := by nlinarith only [hp₀_lt1, sq_nonneg v₀]
    have hu₀_abs : |u₀| < 1 := abs_lt.mpr ⟨by nlinarith only [hu₀_sq], by nlinarith only [hu₀_sq]⟩
    rw [show s₀ = 2 * u₀ from rfl, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hu₀_abs]
  have hv₀_abs_pos : 0 < |v₀| := abs_pos.mpr hz₀_im_ne
  set η : ℝ := min 1 (min ((1 - p₀) / 2) (min (v₀ ^ 2 / 6) (min (ε / 2) (|v₀| * ε / 8))))
  have hη_pos : 0 < η := by
    refine lt_min (by norm_num) (lt_min (by linarith only [hp₀_lt1])
      (lt_min (by positivity) (lt_min (by linarith only [hε]) (by positivity))))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_p : η ≤ (1 - p₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_v : η ≤ v₀ ^ 2 / 6 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη_e1 : η ≤ ε / 2 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη_e2 : η ≤ |v₀| * ε / 8 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  set M : ℕ := max 10 (Nat.ceil (10 / η) + 2)
  have hM10 : 10 ≤ M := le_max_left _ _
  have hM_real : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM10
  have hM_ceil : 10 / η ≤ (M : ℝ) - 2 := by
    have h1 : Nat.ceil (10 / η) + 2 ≤ M := le_max_right _ _
    have h2 : (Nat.ceil (10 / η) : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast h1
    have h3 : 10 / η ≤ (Nat.ceil (10 / η) : ℝ) := Nat.le_ceil _
    linarith only [h2, h3]
  set a : ℤ := 2 * (M : ℤ)
  set b : ℤ := 2 * ⌊(M : ℝ) * s₀⌋ + 1
  set c : ℤ := 2 * ⌊(M : ℝ) * p₀⌋ + 1
  have ha_even : Even a := ⟨(M : ℤ), by ring⟩
  have hb_odd : Odd b := ⟨⌊(M : ℝ) * s₀⌋, rfl⟩
  have hc_odd : Odd c := ⟨⌊(M : ℝ) * p₀⌋, rfl⟩
  have ha_real : (a : ℝ) = 2 * (M : ℝ) := by push_cast [a]; ring
  have hb_err : |(b : ℝ) - (a : ℝ) * s₀| ≤ 2 := by
    have hfl1 : (⌊(M : ℝ) * s₀⌋ : ℝ) ≤ (M : ℝ) * s₀ := Int.floor_le _
    have hfl2 : (M : ℝ) * s₀ - 1 < (⌊(M : ℝ) * s₀⌋ : ℝ) := by
      linarith only [Int.lt_floor_add_one ((M : ℝ) * s₀)]
    have hbr : (b : ℝ) = 2 * (⌊(M : ℝ) * s₀⌋ : ℝ) + 1 := by push_cast [b]; ring
    rw [abs_le, hbr, ha_real]
    constructor <;> linarith only [hfl1, hfl2]
  have hc_err : |(c : ℝ) - (a : ℝ) * p₀| ≤ 2 := by
    have hfl1 : (⌊(M : ℝ) * p₀⌋ : ℝ) ≤ (M : ℝ) * p₀ := Int.floor_le _
    have hfl2 : (M : ℝ) * p₀ - 1 < (⌊(M : ℝ) * p₀⌋ : ℝ) := by
      linarith only [Int.lt_floor_add_one ((M : ℝ) * p₀)]
    have hcr : (c : ℝ) = 2 * (⌊(M : ℝ) * p₀⌋ : ℝ) + 1 := by push_cast [c]; ring
    rw [abs_le, hcr, ha_real]
    constructor <;> linarith only [hfl1, hfl2]
  set P : ℤ[X] := X ^ 3 - C a * X ^ 2 + C b * X - C c
  have ⟨hP_mon, hP_deg⟩ := cubic_monic_deg a b c
  have hP_irr : Irreducible P :=
    irreducible_cubic_int hP_mon hP_deg (cubic_no_int_root ha_even hb_odd hc_odd)
  let fR : ℝ → ℝ := fun x => x ^ 3 - (a : ℝ) * x ^ 2 + (b : ℝ) * x - (c : ℝ)
  have hfR_cont : Continuous fR := by fun_prop
  have ha_ge20 : (20 : ℝ) ≤ (a : ℝ) := by linarith only [ha_real, hM_real]
  have hlo : fR ((a : ℝ) - 3) < 0 := by
    have hb_hi : (b : ℝ) ≤ (a : ℝ) * s₀ + 2 := by linarith only [(abs_le.mp hb_err).2]
    have hc_lo : (a : ℝ) * p₀ - 2 ≤ (c : ℝ) := by linarith only [(abs_le.mp hc_err).1]
    have hs₀_lt2 : s₀ < 2 := (abs_lt.mp hs₀_abs).2
    have hb_le : (b : ℝ) ≤ 2 * (a : ℝ) + 2 := by nlinarith only [hb_hi, hs₀_lt2, ha_ge20]
    have h1 : (b : ℝ) * ((a : ℝ) - 3) ≤ (2 * (a : ℝ) + 2) * ((a : ℝ) - 3) := by
      nlinarith only [hb_le, ha_ge20]
    have h2 : fR ((a : ℝ) - 3) = -3 * ((a : ℝ) - 3) ^ 2 + (b : ℝ) * ((a : ℝ) - 3) - (c : ℝ) := by
      dsimp only [fR]; ring
    nlinarith only [h1, h2, hc_lo, hp₀_pos, ha_ge20]
  have hhi : 0 < fR ((a : ℝ) + 3) := by
    have hb_lo : (a : ℝ) * s₀ - 2 ≤ (b : ℝ) := by linarith only [(abs_le.mp hb_err).1]
    have hc_hi : (c : ℝ) ≤ (a : ℝ) * p₀ + 2 := by linarith only [(abs_le.mp hc_err).2]
    have hs₀_gt : -2 < s₀ := (abs_lt.mp hs₀_abs).1
    have hb_ge : -2 * (a : ℝ) - 2 ≤ (b : ℝ) := by nlinarith only [hb_lo, hs₀_gt, ha_ge20]
    have h1 : (-2 * (a : ℝ) - 2) * ((a : ℝ) + 3) ≤ (b : ℝ) * ((a : ℝ) + 3) := by
      nlinarith only [hb_ge, ha_ge20]
    have h2 : fR ((a : ℝ) + 3) = 3 * ((a : ℝ) + 3) ^ 2 + (b : ℝ) * ((a : ℝ) + 3) - (c : ℝ) := by
      dsimp only [fR]; ring
    nlinarith only [h1, h2, hc_hi, hp₀_lt1, ha_ge20]
  have hmem0 : (0 : ℝ) ∈ Set.Icc (fR ((a : ℝ) - 3)) (fR ((a : ℝ) + 3)) :=
    ⟨le_of_lt hlo, le_of_lt hhi⟩
  obtain ⟨θ, ⟨hθ_lo, hθ_hi⟩, hθ_root⟩ :=
    intermediate_value_Icc (by linarith only [ha_ge20] : (a : ℝ) - 3 ≤ (a : ℝ) + 3)
      hfR_cont.continuousOn hmem0
  have hθ_ge : 2 * (M : ℝ) - 3 ≤ θ := by linarith only [hθ_lo, ha_real]
  have hθ_pos : 0 < θ := by linarith only [hθ_ge, hM_real]
  have hθ_gt1 : 1 < θ := by linarith only [hθ_ge, hM_real]
  have haeval_θ : Polynomial.aeval θ P = 0 := by
    dsimp only [P]
    simpa [fR, map_sub, map_add, map_mul, map_pow] using hθ_root
  have hInt : IsIntegral ℤ θ := ⟨P, hP_mon, haeval_θ⟩
  have hminpoly : minpoly ℤ θ = P := by
    have hdvd : minpoly ℤ θ ∣ P := minpoly.isIntegrallyClosed_dvd hInt haeval_θ
    rcases hdvd with ⟨q, hq⟩
    have hqu : IsUnit q :=
      (hP_irr.isUnit_or_isUnit hq).resolve_left (minpoly.not_isUnit ℤ θ)
    have hassoc : Associated (minpoly ℤ θ) P := ⟨hqu.unit, by rw [hq]; simp⟩
    exact Polynomial.eq_of_monic_of_associated (minpoly.monic hInt) hP_mon hassoc
  set s : ℝ := (a : ℝ) - θ
  set p : ℝ := (c : ℝ) / θ
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
  have hcp : (c : ℝ) = θ * p := by dsimp only [p]; field_simp
  have hbp : (b : ℝ) = θ * s + p := by
    have h0 : θ ^ 3 - (a : ℝ) * θ ^ 2 + (b : ℝ) * θ - (c : ℝ) = 0 := hθ_root
    have h1 : θ * ((b : ℝ) - (θ * s + p)) = 0 := by
      dsimp only [s]; linear_combination h0 + hcp
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hθ_ne
    · linarith only [h]
  have hfactor : ∀ z' : ℂ, Polynomial.aeval z' P =
      (z' - (θ : ℂ)) * (z' ^ 2 - (s : ℂ) * z' + (p : ℂ)) := by
    intro z'
    dsimp only [P]
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [eq_intCast]
    have haC : ((a : ℤ) : ℂ) = (θ : ℂ) + (s : ℂ) := by
      have : (a : ℝ) = θ + s := by dsimp only [s]; ring
      exact_mod_cast this
    have hbC : ((b : ℤ) : ℂ) = (θ : ℂ) * (s : ℂ) + (p : ℂ) := by exact_mod_cast hbp
    have hcC : ((c : ℤ) : ℂ) = (θ : ℂ) * (p : ℂ) := by exact_mod_cast hcp
    rw [haC, hbC, hcC]
    ring
  have h2M3_pos : (0 : ℝ) < 2 * (M : ℝ) - 3 := by linarith only [hM_real]
  set t : ℝ := 10 / (2 * (M : ℝ) - 3)
  have ht_le_η : t ≤ η := by
    dsimp only [t]
    rw [div_le_iff₀ h2M3_pos]
    have h1 : 10 ≤ η * ((M : ℝ) - 2) := by
      have := (div_le_iff₀ hη_pos).mp hM_ceil
      linarith only [this]
    nlinarith only [h1, hη_pos, hM_real]
  have hp_err : |p - p₀| ≤ t := by
    have heq : p - p₀ = ((c : ℝ) - (a : ℝ) * p₀ + ((a : ℝ) - θ) * p₀) / θ := by
      dsimp only [p]; field_simp; ring
    rw [heq, abs_div, abs_of_pos hθ_pos]
    have hnum : |(c : ℝ) - (a : ℝ) * p₀ + ((a : ℝ) - θ) * p₀| ≤ 5 := by
      have h1 := abs_add_le ((c : ℝ) - (a : ℝ) * p₀) (((a : ℝ) - θ) * p₀)
      have h2 : |((a : ℝ) - θ) * p₀| ≤ 3 := by
        rw [abs_mul, abs_of_pos hp₀_pos]
        have h3 : |(a : ℝ) - θ| ≤ 3 := abs_le.mpr ⟨by linarith only [hθ_hi], by linarith only [hθ_lo]⟩
        nlinarith only [h3, hp₀_pos, hp₀_lt1]
      linarith only [h1, h2, hc_err]
    calc |(c : ℝ) - (a : ℝ) * p₀ + ((a : ℝ) - θ) * p₀| / θ
        ≤ 5 / θ := by gcongr
      _ ≤ 5 / (2 * (M : ℝ) - 3) := by gcongr
      _ ≤ 10 / (2 * (M : ℝ) - 3) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt h2M3_pos)
  have hp_abs_le2 : |p| ≤ 2 := by
    have h1 := abs_le.mp (hp_err.trans (ht_le_η.trans hη_le1))
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, hp₀_pos, hp₀_lt1]
  have hs_err : |s - s₀| ≤ t := by
    have heq : s - s₀ = ((b : ℝ) - (a : ℝ) * s₀ + ((a : ℝ) - θ) * s₀ - p) / θ := by
      have h1 : θ * (s - s₀) = (b : ℝ) - (a : ℝ) * s₀ + ((a : ℝ) - θ) * s₀ - p := by
        dsimp only [s]; linear_combination -hbp
      field_simp; linarith only [h1]
    rw [heq, abs_div, abs_of_pos hθ_pos]
    have hnum : |(b : ℝ) - (a : ℝ) * s₀ + ((a : ℝ) - θ) * s₀ - p| ≤ 10 := by
      have h1 := abs_sub ((b : ℝ) - (a : ℝ) * s₀ + ((a : ℝ) - θ) * s₀) p
      have h2 := abs_add_le ((b : ℝ) - (a : ℝ) * s₀) (((a : ℝ) - θ) * s₀)
      have h3 : |((a : ℝ) - θ) * s₀| ≤ 6 := by
        rw [abs_mul]
        have h4 : |(a : ℝ) - θ| ≤ 3 := abs_le.mpr ⟨by linarith only [hθ_hi], by linarith only [hθ_lo]⟩
        nlinarith only [h4, hs₀_abs, abs_nonneg s₀]
      linarith only [h1, h2, h3, hb_err, hp_abs_le2]
    calc |(b : ℝ) - (a : ℝ) * s₀ + ((a : ℝ) - θ) * s₀ - p| / θ
        ≤ 10 / θ := by gcongr
      _ ≤ 10 / (2 * (M : ℝ) - 3) := by gcongr
  have hp_lt1 : p < 1 := by
    have h1 := (abs_le.mp (hp_err.trans (ht_le_η.trans hη_p))).2
    linarith only [h1, hp₀_lt1]
  set D : ℝ := p - s ^ 2 / 4
  have hD_err : |D - v₀ ^ 2| ≤ 3 * t := by
    have hD0 : p₀ - s₀ ^ 2 / 4 = v₀ ^ 2 := by dsimp only [p₀, s₀]; ring
    have heq : D - v₀ ^ 2 = (p - p₀) - (s - s₀) * (s + s₀) / 4 := by
      dsimp only [D]; linarith only [hD0]
    rw [heq]
    have hs_abs_le3 : |s| ≤ 3 := by
      have h1 := abs_le.mp (hs_err.trans (ht_le_η.trans hη_le1))
      have h2 := abs_lt.mp hs₀_abs
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hss₀ : |s + s₀| ≤ 5 := by
      have h1 := abs_add_le s s₀
      linarith only [h1, hs_abs_le3, hs₀_abs]
    have hprod : |(s - s₀) * (s + s₀) / 4| ≤ 5 / 4 * t := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith only [hs_err, hss₀, abs_nonneg (s - s₀)]
    have hsub := abs_sub (p - p₀) ((s - s₀) * (s + s₀) / 4)
    have ht_nonneg : 0 ≤ t := by dsimp only [t]; positivity
    linarith only [hsub, hp_err, hprod, ht_nonneg]
  have hD_pos : 0 < D := by
    have h1 := (abs_le.mp hD_err).1
    have h2 : 3 * t ≤ v₀ ^ 2 / 2 := by linarith only [ht_le_η, hη_v]
    nlinarith only [h1, h2, sq_pos_of_ne_zero hz₀_im_ne]
  set z : ℂ := ⟨s / 2, if 0 < v₀ then Real.sqrt D else -Real.sqrt D⟩
  have hsqD : Real.sqrt D ^ 2 = p - s ^ 2 / 4 := Real.sq_sqrt (le_of_lt hD_pos)
  have hz_quad : z ^ 2 - (s : ℂ) * z + (p : ℂ) = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero, z]
      split_ifs <;> nlinarith only [hsqD]
    · simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero, z]
      split_ifs <;> ring
  have hz_norm_sq : ‖z‖ ^ 2 = p := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z]
    split_ifs <;> nlinarith only [hsqD]
  have hz_norm_lt1 : ‖z‖ < 1 := by
    nlinarith only [norm_nonneg z, hz_norm_sq, hp_lt1]
  have hz_ne_θ : z ≠ (θ : ℂ) := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.ofReal_im, z] at him
    have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    split_ifs at him <;> linarith only [him, hsqrt_pos]
  have hquad_factor : ∀ w' : ℂ,
      w' ^ 2 - (s : ℂ) * w' + (p : ℂ) = (w' - z) * (w' - starRingEnd ℂ z) := by
    intro w'
    have hsum : z + starRingEnd ℂ z = (s : ℂ) := by
      apply Complex.ext
      · simp [z]
      · simp [z]
    have hprod : z * starRingEnd ℂ z = (p : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, z]
        split_ifs <;> nlinarith only [hsqD]
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im, z]
        split_ifs <;> ring
    linear_combination w' * hsum - hprod
  have hPisot : IsPisot θ := by
    refine ⟨hInt, hθ_gt1, ?_⟩
    intro w' hw' hne
    rw [hminpoly, hfactor, mul_eq_zero] at hw'
    have hq0 : w' ^ 2 - (s : ℂ) * w' + (p : ℂ) = 0 :=
      hw'.resolve_left (sub_ne_zero.mpr hne)
    rw [hquad_factor, mul_eq_zero] at hq0
    rcases hq0 with h1 | h2
    · rw [sub_eq_zero.mp h1]; exact hz_norm_lt1
    · rw [sub_eq_zero.mp h2, Complex.norm_conj]; exact hz_norm_lt1
  have hz_mem : z ∈ pisotConjugates := by
    refine ⟨θ, hPisot, ?_, hz_ne_θ⟩
    rw [hminpoly, hfactor, hz_quad, mul_zero]
  refine ⟨z, hz_mem, ?_⟩
  have hre : |(z - z₀).re| ≤ ε / 4 := by
    have h1 : (z - z₀).re = (s - s₀) / 2 := by simp [z, u₀, s₀]; ring
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hs_err, ht_le_η, hη_e1]
  have him : |(z - z₀).im| ≤ 3 * ε / 8 := by
    have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have hdiff_eq : |(z - z₀).im| = abs (Real.sqrt D - |v₀|) := by
      simp only [Complex.sub_im, z, v₀]
      split_ifs with hv
      · rw [abs_of_pos hv]
      · have hv_neg : v₀ < 0 := lt_of_le_of_ne (not_lt.mp hv) hz₀_im_ne
        rw [abs_of_neg hv_neg, show -Real.sqrt D - v₀ = -(Real.sqrt D - -v₀) by ring, abs_neg]
    rw [hdiff_eq]
    have hdenom : 0 < Real.sqrt D + |v₀| := by linarith only [hsqrt_pos, hv₀_abs_pos]
    have hmul : abs (Real.sqrt D - |v₀|) * (Real.sqrt D + |v₀|) = |D - v₀ ^ 2| := by
      rw [← abs_of_pos hdenom, ← abs_mul]
      congr 1
      have hsqv : |v₀| ^ 2 = v₀ ^ 2 := sq_abs v₀
      have hsqD0 : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
      nlinarith only [hsqD0, hsqv]
    have hdiv : abs (Real.sqrt D - |v₀|) ≤ |D - v₀ ^ 2| / |v₀| := by
      rw [le_div_iff₀ hv₀_abs_pos]
      nlinarith only [hmul, hsqrt_pos, abs_nonneg (Real.sqrt D - |v₀|)]
    have hbound : |D - v₀ ^ 2| ≤ 3 * (|v₀| * ε / 8) := by
      linarith only [hD_err, ht_le_η, hη_e2]
    calc abs (Real.sqrt D - |v₀|) ≤ |D - v₀ ^ 2| / |v₀| := hdiv
      _ ≤ (3 * (|v₀| * ε / 8)) / |v₀| := by gcongr
      _ = 3 * ε / 8 := by field_simp
  have hle : ‖z - z₀‖ ≤ |(z - z₀).re| + |(z - z₀).im| := Complex.norm_le_abs_re_add_abs_im (z - z₀)
  linarith only [hle, hre, him, hε]

/-- Any point in the closed unit disk is in the closure of `pisotConjugates`. -/
private lemma mem_closure_pisotConjugates {w : ℂ} (hw : ‖w‖ ≤ 1) :
    w ∈ closure pisotConjugates := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith only [hε]) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_qtr : δ ≤ 1 / 4 := min_le_right _ _
  set w₁ : ℂ := ((1 - δ : ℝ) : ℂ) * w
  have hw₁_norm : ‖w₁‖ ≤ 1 - δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hδ_le_qtr])]
    nlinarith only [hw, norm_nonneg w, hδ_le_qtr]
  have hw₁_dist : ‖w₁ - w‖ ≤ δ := by
    have hsub : w₁ - w = ((-δ : ℝ) : ℂ) * w := by dsimp only [w₁]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
    nlinarith only [hw, norm_nonneg w, hδ_pos]
  set z₀ : ℂ := if w₁.im = 0 then w₁ + ((δ / 2 : ℝ) : ℂ) * Complex.I else w₁
  have hz₀_im_ne : z₀.im ≠ 0 := by
    dsimp only [z₀]
    split_ifs with him
    · simp [him]; linarith only [hδ_pos]
    · exact him
  have hz₀_norm : ‖z₀‖ < 1 := by
    dsimp only [z₀]
    split_ifs with him
    · have htri : ‖w₁ + ((δ / 2 : ℝ) : ℂ) * Complex.I‖ ≤ ‖w₁‖ + ‖((δ / 2 : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
      have hi : ‖((δ / 2 : ℝ) : ℂ) * Complex.I‖ = δ / 2 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by linarith only [hδ_pos])]
      linarith only [htri, hw₁_norm, hi, hδ_pos]
    · linarith only [hw₁_norm, hδ_pos]
  have hz₀_dist : ‖z₀ - w‖ < ε / 2 := by
    have hstep : ‖z₀ - w₁‖ ≤ δ / 2 := by
      dsimp only [z₀]
      split_ifs with him
      · simp [abs_of_pos hδ_pos]
      · simp; linarith only [hδ_pos]
    have htri : ‖z₀ - w‖ ≤ ‖z₀ - w₁‖ + ‖w₁ - w‖ := by
      calc ‖z₀ - w‖ = ‖(z₀ - w₁) + (w₁ - w)‖ := by ring_nf
        _ ≤ ‖z₀ - w₁‖ + ‖w₁ - w‖ := norm_add_le _ _
    linarith only [htri, hstep, hw₁_dist, hδ_le_eps, hε]
  obtain ⟨z, hz_mem, hz_dist⟩ := exists_pisotConjugate_near hz₀_norm hz₀_im_ne (by linarith only [hε] : 0 < ε / 2)
  refine ⟨z, hz_mem, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖z - w‖ = ‖(z - z₀) + (z₀ - w)‖ := by ring_nf
    _ ≤ ‖z - z₀‖ + ‖z₀ - w‖ := norm_add_le _ _
    _ < ε := by linarith only [hz_dist, hz₀_dist]

end OMA.MO377237Proof

open OMA.S_mo_377237 OMA.MO377237Proof in
theorem OMA.solution : type_of% @OMA.S_mo_377237.main := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  exact mem_closure_pisotConjugates hw
