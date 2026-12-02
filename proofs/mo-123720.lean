import OMAStatements.S_mo_123720
import Mathlib

/-!
Disproof: for `n = 1` the matrix `(1/p)` is not an exponential.  If `∑ X^k / k!` converges at
`x ∈ ℂ_p`, its terms tend to `0`.  With `t_k = ‖x^k / k!‖` and `q = ‖x‖^(p-1) * p`, Legendre's
formula `(p-1) v_p(k!) = k - s_p(k)` gives `t_k^(p-1) ≤ q^k` and `t_(p^m)^(p-1) = q^(p^m) / p`.
So `q ≤ 1` (otherwise `t_(p^m)` stays away from `0`), every term has norm at most `1`, and by the
ultrametric inequality the sum has norm at most `1`, while `‖1/p‖ = p`.
-/

private lemma normNat (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicComplex.norm_extends']
  congr 1
  simp

private lemma normFact (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    ‖((k.factorial : ℕ) : ℂ_[p])‖ = ((p : ℝ) ^ (padicValNat p k.factorial))⁻¹ := by
  rw [normNat, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast k.factorial_ne_zero),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]

private lemma digits_pow (p : ℕ) [hp : Fact p.Prime] (m : ℕ) : (p.digits (p ^ m)).sum = 1 := by
  have h := Nat.digits_base_pow_mul (b := p) (k := m) (m := 1) hp.out.one_lt one_pos
  rw [mul_one] at h
  rw [h, Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt]
  simp

private lemma key (p : ℕ) [hp : Fact p.Prime] (x s : ℂ_[p])
    (hs : HasSum (fun k : ℕ => ((k.factorial : ℂ_[p]))⁻¹ * x ^ k) s) : ‖s‖ ≤ 1 := by
  set a := ‖x‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  set P : ℝ := (p : ℝ) with hP
  have hP1 : 1 < P := by rw [hP]; exact_mod_cast hp.out.one_lt
  have hP0 : 0 < P := by linarith
  set v : ℕ → ℕ := fun k => padicValNat p k.factorial with hv
  have hterm : ∀ k : ℕ, ‖((k.factorial : ℂ_[p]))⁻¹ * x ^ k‖ = P ^ (v k) * a ^ k := by
    intro k
    rw [norm_mul, norm_inv, normFact, inv_inv, norm_pow]
  set t : ℕ → ℝ := fun k => P ^ (v k) * a ^ k with ht
  have ht0 : ∀ k, 0 ≤ t k := fun k => by positivity
  have htp : ∀ k, t k ^ (p - 1) = P ^ ((p - 1) * v k) * (a ^ (p - 1)) ^ k := by
    intro k
    simp only [ht, mul_pow, ← pow_mul]
    ring_nf
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  set q : ℝ := a ^ (p - 1) * P with hq
  have hlim : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have := hs.summable.tendsto_atTop_zero.norm
    rw [norm_zero] at this
    refine this.congr fun k => ?_
    rw [hterm]
  -- q ≤ 1
  have hq1 : q ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hbound : ∀ m : ℕ, 1 / P ≤ t (p ^ m) ^ (p - 1) := by
      intro m
      rw [htp]
      have e1 : (p - 1) * v (p ^ m) = p ^ m - 1 := by
        simp only [hv]
        rw [sub_one_mul_padicValNat_factorial, digits_pow]
      rw [e1]
      have hpm : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.out.pos
      have e2 : P ^ (p ^ m - 1) * (a ^ (p - 1)) ^ p ^ m = q ^ (p ^ m) / P := by
        rw [hq, mul_pow, ← pow_sub_mul_pow P hpm, pow_one]
        field_simp
      rw [e2]
      apply div_le_div_of_nonneg_right _ hP0.le
      exact one_le_pow₀ hcon.le
    have h1 : Filter.Tendsto (fun m : ℕ => t (p ^ m) ^ (p - 1)) Filter.atTop (nhds 0) := by
      have := (hlim.pow (p - 1)).comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)
      rw [zero_pow hp1] at this
      exact this
    have h2 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / P by positivity))
    obtain ⟨m, hm⟩ := h2.exists
    exact absurd (hbound m) (not_le.2 hm)
  have hle : ∀ k, t k ≤ 1 := by
    intro k
    rw [← pow_le_one_iff_of_nonneg (ht0 k) hp1, htp]
    have e : (p - 1) * v k ≤ k := by
      simp only [hv]
      rw [sub_one_mul_padicValNat_factorial]
      omega
    calc P ^ ((p - 1) * v k) * (a ^ (p - 1)) ^ k ≤ P ^ k * (a ^ (p - 1)) ^ k := by
          gcongr
          exact hP1.le
      _ = q ^ k := by rw [hq, mul_pow, mul_comm]
      _ ≤ 1 := pow_le_one₀ (by positivity) hq1
  rw [← hs.tsum_eq]
  refine (IsUltrametricDist.norm_tsum_le _).trans ?_
  refine ciSup_le fun k => ?_
  rw [hterm]
  exact hle k

private lemma pow00 {R : Type*} [CommRing R] (X : Matrix (Fin 1) (Fin 1) R) (k : ℕ) :
    (X ^ k) 0 0 = (X 0 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem OMA.solution : type_of% @OMA.S_mo_123720.main := by
  intro p hp h
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  let u : (ℂ_[p])ˣ := Units.mk0 ((p : ℂ_[p])⁻¹) (inv_ne_zero hp0)
  let A : (Matrix (Fin 1) (Fin 1) ℂ_[p])ˣ :=
    Units.map (algebraMap ℂ_[p] (Matrix (Fin 1) (Fin 1) ℂ_[p])).toMonoidHom u
  obtain ⟨X, hX⟩ := h 1 one_pos A
  have h00 : HasSum (fun k : ℕ => ((k.factorial : ℂ_[p]))⁻¹ * (X 0 0) ^ k) (p : ℂ_[p])⁻¹ := by
    have := Pi.hasSum.1 (Pi.hasSum.1 hX 0) 0
    convert this using 1
    · ext k
      simp [pow00]
    · simp [A, u, Matrix.algebraMap_matrix_apply]
  have := key p _ _ h00
  rw [norm_inv, normNat, Padic.norm_p, inv_inv] at this
  have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  linarith
