import OMAReductions.R_mo_234062_R1

namespace MO234062Reciprocal
open Finset Complex OMA.S_mo_234062
open scoped ComplexConjugate

private noncomputable def coeff (N k : ℕ) (s : ℂ) : ℂ :=
  ∑ q ∈ range (N - k), ((N - 1).choose q : ℂ) * ((N - 1).choose (k + q) : ℂ) *
    s ^ (N - 1 - k - q)

private theorem reflectCoeff {N k : ℕ} (hk : k < N) {s : ℂ} (hs : s ≠ 0) :
    s ^ (N-1) * coeff N k s⁻¹ = s^k * coeff N k s := by
  unfold coeff
  rw [← sum_range_reflect (fun q => ((N - 1).choose q : ℂ) *
    ((N - 1).choose (k + q) : ℂ) * s ^ (N - 1 - k - q)) (N - k)]
  simp only [mul_sum]
  apply sum_congr rfl
  intro q hq
  have hq' := mem_range.mp hq
  let r := N-k-1-q
  have h1 : N-1-(k+q) = r := by omega
  have h2 : N-1-q = k+r := by omega
  have h3 : N-1-k-q = r := by omega
  have h4 : N-1-k-r = q := by omega
  have h5 : N-1 = (k+q)+r := by omega
  have hr1 : (N-1).choose r = (N-1).choose (k+q) := by
    rw [← h1, Nat.choose_symm (by omega)]
  have hr2 : (N-1).choose (k+r) = (N-1).choose q := by
    rw [← h2, Nat.choose_symm (by omega)]
  change s^(N-1) * (((N-1).choose q : ℂ) * ((N-1).choose (k+q) : ℂ) * s⁻¹^(N-1-k-q)) =
    s^k * (((N-1).choose r : ℂ) * ((N-1).choose (k+r) : ℂ) * s^(N-1-k-r))
  rw [h3, h4, hr1, hr2, h5, pow_add s (k+q), pow_add s k, inv_pow]
  field_simp [hs]

private theorem uniformWeights {N : ℕ} (b : Fin N → ℂ) (w : Fin N → ℝ)
    {s : ℝ} (hs : 0 < s) (hb : ∀ j, normSq (b j) = s) (hw : ∀ j, 0 < w j)
    (mom : ∀ k : ℕ, 1 ≤ k → k < N → ∑ j, (w j : ℂ) * (b j)^k = 0) :
    ∀ i j, w i = w j := by
  classical
  intro i j
  have hbn (t : Fin N) : b t ≠ 0 := by
    intro h
    have := hb t
    rw [h, normSq_zero] at this
    linarith
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have invB (t : Fin N) : (b t)⁻¹ = (s : ℂ)⁻¹ * conj (b t) := by
    apply inv_eq_of_mul_eq_one_left
    rw [mul_assoc, mul_comm (conj (b t)), mul_conj, hb, inv_mul_cancel₀ hsC]
  have imom (k : ℕ) (hk : 1 ≤ k) (hN : k < N) : ∑ t, (w t : ℂ) * ((b t)⁻¹)^k = 0 := by
    have h := congrArg (conj : ℂ →+* ℂ) (mom k hk hN)
    simp only [map_sum, map_mul, map_pow, conj_ofReal, map_zero] at h
    simp_rw [invB, mul_pow, ← mul_assoc, mul_comm (↑(w _) : ℂ) ((s : ℂ)⁻¹ ^ k), mul_assoc]
    rw [← mul_sum, h, mul_zero]
  let T : ℂ := ∑ t, (w t : ℂ)
  have hT : T ≠ 0 := by
    have hp : (0 : ℝ) < ∑ t, w t := sum_pos' (fun t _ => (hw t).le) ⟨i, mem_univ i, hw i⟩
    have he : T = ((∑ t, w t : ℝ) : ℂ) := by simp [T]
    rw [he]
    exact_mod_cast hp.ne'
  let B : Matrix (Fin N) (Fin N) ℂ := fun k t => (b t)^k.val
  let D : Matrix (Fin N) (Fin N) ℂ := fun t k => ((w t : ℂ) / T) * ((b t)⁻¹)^k.val
  have rowTerm (z : ℂ) (hz : z ≠ 0) (k l : ℕ) (h : l ≤ k) :
      z^k * z⁻¹^l = z^(k-l) := by
    calc
      _ = (z^(k-l) * z^l) * z⁻¹^l := by rw [← pow_add, Nat.sub_add_cancel h]
      _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  have rowTerm' (z : ℂ) (hz : z ≠ 0) (k l : ℕ) (h : k ≤ l) :
      z^k * z⁻¹^l = z⁻¹^(l-k) := by
    simpa [inv_inv, mul_comm] using rowTerm z⁻¹ (inv_ne_zero hz) l k h
  have hBD : B * D = 1 := by
    ext k l
    rw [Matrix.mul_apply]
    change (∑ t, (b t)^k.val * ((w t : ℂ) / T * ((b t)⁻¹)^l.val)) = (1 : Matrix _ _ ℂ) k l
    have form : (∑ t, (b t)^k.val * ((w t : ℂ) / T * ((b t)⁻¹)^l.val)) =
        (∑ t, (w t : ℂ) * ((b t)^k.val * ((b t)⁻¹)^l.val)) / T := by
      rw [sum_div]
      apply sum_congr rfl
      intro t _
      ring
    rw [form]
    rcases lt_trichotomy k.val l.val with h | h | h
    · have hne : k ≠ l := fun e => h.ne (congrArg Fin.val e)
      have hm := imom (l.val-k.val) (by omega) (by have := l.isLt; omega)
      simp_rw [rowTerm' _ (hbn _) _ _ h.le]
      rw [hm, zero_div, Matrix.one_apply_ne hne]
    · have e := Fin.ext h
      subst l
      simp_rw [rowTerm _ (hbn _) _ _ (le_refl _), Nat.sub_self, pow_zero, mul_one]
      exact (div_self hT).trans (Matrix.one_apply_eq k).symm
    · have hne : k ≠ l := fun e => h.ne (congrArg Fin.val e.symm)
      have hm := mom (k.val-l.val) (by omega) (by have := k.isLt; omega)
      simp_rw [rowTerm _ (hbn _) _ _ h.le]
      rw [hm, zero_div, Matrix.one_apply_ne hne]
  have hDB : D * B = 1 := mul_eq_one_comm.mp hBD
  have diag (t : Fin N) : (N : ℂ) * ((w t : ℂ) / T) = 1 := by
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M t t) hDB
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    change (∑ k : Fin N, ((w t : ℂ) / T * ((b t)⁻¹)^k.val) * (b t)^k.val) = 1 at h
    simpa only [mul_assoc, ← mul_pow, inv_mul_cancel₀ (hbn t), one_pow, mul_one, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have e := mul_left_cancel₀ hN ((diag i).trans (diag j).symm)
  exact ofReal_injective ((div_left_inj' hT).1 e)

private theorem reciprocal : OMA.R_mo_234062_R1.H2 := by
  classical
  intro N hN a s hs hmom radii
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let b (j : Fin N) := if normSq (a j) = s then a j else (s : ℂ) * a j
  let w (j : Fin N) := if normSq (a j) = s then s^(N-1) else 1
  have hw (j : Fin N) : 0 < w j := by unfold w; split <;> positivity
  have hb (j : Fin N) : normSq (b j) = s := by
    by_cases h : normSq (a j) = s
    · simpa [b, h]
    · have hi := (radii j).resolve_left h
      simp only [b, if_neg h, normSq_mul, normSq_ofReal, hi]
      field_simp [hs.ne']
  have weighted (k : ℕ) (hk : 1 ≤ k) (hkN : k < N) : ∑ j, (w j : ℂ) * (b j)^k = 0 := by
    have hc : coeff N k (s : ℂ) ≠ 0 := by
      have hp := OMA.R_mo_234062_R1.coeff_pos (N := N) (k := k) hkN s hs.le
      have hn := ne_of_gt hp
      have hc' : coeff N k (s : ℂ) = ((∑ q ∈ range (N-k),
          ((N-1).choose q : ℝ) * ((N-1).choose (k+q) : ℝ) * s^(N-1-k-q) : ℝ) : ℂ) := by
        unfold coeff
        push_cast
        rfl
      rw [hc']
      exact_mod_cast hn
    have form : (s : ℂ)^(N-1) * moment a (fun j => (normSq (a j) : ℂ)) k =
        coeff N k (s : ℂ) * ∑ j, (w j : ℂ) * (b j)^k := by
      unfold moment
      simp only [mul_sum, ← sum_mul]
      apply sum_congr rfl
      intro j _
      change (s : ℂ)^(N-1) * (coeff N k (normSq (a j) : ℂ) * (a j)^k) = _
      by_cases h : normSq (a j) = s
      · simp only [b, w, h, if_pos, ofReal_pow]
        ring
      · have hi := (radii j).resolve_left h
        simp only [b, w, if_neg h, ofReal_one, one_mul, hi, ofReal_inv, mul_pow]
        rw [← mul_assoc, reflectCoeff hkN hsC]
        ring
    rw [hmom k hk hkN, mul_zero] at form
    exact (mul_eq_zero.mp form.symm).resolve_left hc
  have hwEq := uniformWeights b w hs hb hw weighted
  intro i j
  rcases radii i with hi | hi <;> rcases radii j with hj | hj
  · exact hi.trans hj.symm
  · by_cases he : s = s⁻¹
    · exact hi.trans (he.trans hj.symm)
    have hn : normSq (a j) ≠ s := fun h => he (h.symm.trans hj)
    have hw' : s^(N-1) = 1 := by simpa [w, hi, hn] using hwEq i j
    have h1 : s = 1 := by
      apply (pow_left_inj₀ hs.le (by norm_num : (0:ℝ) ≤ 1) (by omega : N-1 ≠ 0)).mp
      simpa using hw'
    exact (he (by simp [h1])).elim
  · by_cases he : s = s⁻¹
    · exact hi.trans (he.symm.trans hj.symm)
    have hn : normSq (a i) ≠ s := fun h => he (h.symm.trans hi)
    have hw' : s^(N-1) = 1 := by simpa [w, hj, hn] using hwEq j i
    have h1 : s = 1 := by
      apply (pow_left_inj₀ hs.le (by norm_num : (0:ℝ) ≤ 1) (by omega : N-1 ≠ 0)).mp
      simpa using hw'
    exact (he (by simp [h1])).elim
  · exact hi.trans hj.symm

end MO234062Reciprocal

/-- Brean0's reciprocal-radius observation: reflection to a single radius gives
weighted vanishing moments. The square Vandermonde matrix forces uniform weights. -/
theorem OMA.solution : OMA.R_mo_234062_R1.H2 := MO234062Reciprocal.reciprocal
