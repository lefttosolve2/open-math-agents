import OMAStatements.S_mo_224035

open OMA.S_mo_224035

lemma cpow_shift (p : ℕ) (hpp : p.Prime) (r : ℕ) (hr : 0 < r) (s : ℂ) (j n : ℕ) :
    (p : ℂ) ^ (-((s + 2 * Real.pi * Complex.I * j / (r * Real.log p)) * (n + 1))) =
      (p : ℂ) ^ (-(s * (n + 1))) *
        (Complex.exp (-(2 * Real.pi * Complex.I / r))) ^ (j * (n + 1)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
  have hL : Real.log p ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    exact (Real.log_pos this).ne'
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hlog : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, hlog,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hL' : (Real.log p : ℂ) ≠ 0 := by exact_mod_cast hL
  generalize (Real.log (p : ℝ) : ℂ) = Lc at hL' ⊢
  push_cast
  field_simp
  ring

lemma w_prim (r : ℕ) (hr : 0 < r) :
    IsPrimitiveRoot (Complex.exp (-(2 * Real.pi * Complex.I / r))) r := by
  have h := (Complex.isPrimitiveRoot_exp r hr.ne').inv
  rw [← Complex.exp_neg] at h
  have e : -(2 * (Real.pi : ℂ) * Complex.I / r) = -(2 * Real.pi * Complex.I / r) := rfl
  exact h

lemma term_eq (p : ℕ) (r : ℕ) (hr : 0 < r) (N : ℕ → ℕ) (s : ℂ) (m n : ℕ)
    (hn : n + 1 = r * (m + 1)) :
    (r : ℂ) * ((N (n + 1) : ℂ) / (n + 1) * (p : ℂ) ^ (-(s * (n + 1)))) =
      (N (r * (m + 1)) : ℂ) / (m + 1) * (((p ^ r : ℕ) : ℂ) ^ (-(s * (m + 1)))) := by
  have hn' : (n : ℂ) + 1 = r * (m + 1) := by exact_mod_cast hn
  rw [hn, hn']
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm0 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have : -(s * (r * ((m : ℂ) + 1))) = (r : ℕ) * (-(s * (m + 1))) := by ring
  rw [this, Complex.natCast_cpow_natCast_mul]
  push_cast
  field_simp

lemma card_bound (p : ℕ) [Fact p.Prime] {k : ℕ} {ι : Type}
    (f : ι → MvPolynomial (Fin k) (ZMod p)) (n : ℕ) :
    ptCount p f (n + 1) ≤ p ^ ((n + 1) * k) := by
  unfold ptCount
  calc Nat.card {x : Fin k → GaloisField p (n + 1) // ∀ i, MvPolynomial.aeval x (f i) = 0}
      ≤ Nat.card (Fin k → GaloisField p (n + 1)) := Finite.card_subtype_le _
    _ = (p ^ (n + 1)) ^ k := by
      rw [Nat.card_fun, Nat.card_fin, GaloisField.card p (n + 1) (Nat.succ_ne_zero n)]
    _ = p ^ ((n + 1) * k) := by rw [pow_mul]

lemma abstract_id (p : ℕ) (hpp : p.Prime) (r : ℕ) (hr : 0 < r) (k : ℕ) (N : ℕ → ℕ)
    (hN : ∀ n, N (n + 1) ≤ p ^ ((n + 1) * k)) (s : ℂ) (hs : (k : ℝ) < s.re) :
    Complex.exp (∑' m : ℕ, (N (r * (m + 1)) : ℂ) / (m + 1) *
        (((p ^ r : ℕ) : ℂ) ^ (-(s * (m + 1))))) =
    ∏ j ∈ Finset.range r, Complex.exp (∑' n : ℕ, (N (n + 1) : ℂ) / (n + 1) *
        ((p : ℂ) ^ (-((s + 2 * Real.pi * Complex.I * j / (r * Real.log p)) * (n + 1))))) := by
  set w : ℂ := Complex.exp (-(2 * Real.pi * Complex.I / r)) with hw
  have hprim : IsPrimitiveRoot w r := w_prim r hr
  have hw1 : ‖w‖ = 1 := hprim.norm'_eq_one hr.ne'
  set a : ℕ → ℂ := fun n => (N (n + 1) : ℂ) / (n + 1) * (p : ℂ) ^ (-(s * (n + 1))) with ha
  have hrew : ∀ j : ℕ, (∑' n : ℕ, (N (n + 1) : ℂ) / (n + 1) *
        ((p : ℂ) ^ (-((s + 2 * Real.pi * Complex.I * j / (r * Real.log p)) * (n + 1))))) =
      ∑' n, a n * w ^ (j * (n + 1)) := by
    intro j
    refine tsum_congr fun n => ?_
    rw [cpow_shift p hpp r hr s j n, ← mul_assoc]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set ρ : ℝ := (p : ℝ) ^ ((k : ℝ) - s.re) with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos hp0 _).le
  have hbound : ∀ n, ‖a n‖ ≤ ρ ^ (n + 1) := by
    intro n
    have e : ρ ^ (n + 1) = (p : ℝ) ^ ((n + 1) * k) * (p : ℝ) ^ (-(s.re * (n + 1))) := by
      rw [hρ, ← Real.rpow_mul_natCast hp0.le, ← Real.rpow_natCast (p : ℝ) ((n + 1) * k),
        ← Real.rpow_add hp0]
      congr 1
      push_cast
      ring
    rw [e, ha]
    simp only
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hpp.pos]
    have h1 : ((N (n + 1) : ℕ) : ℝ) ≤ (p : ℝ) ^ ((n + 1) * k) := by exact_mod_cast hN n
    have h2 : ((N (n + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((n + 1) * k) := by
      refine le_trans (div_le_self (Nat.cast_nonneg _) ?_) h1
      exact_mod_cast Nat.succ_pos n
    have e2 : (-(s * ((n : ℂ) + 1))).re = -(s.re * (n + 1)) := by
      simp [Complex.mul_re]
    rw [e2]
    have h3 : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [h3, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hp0.le _)
  have hgeo : Summable (fun n : ℕ => ρ ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one hρ0 hρ1).mul_left ρ
    simpa [pow_succ, mul_comm] using this
  have hsumj : ∀ j : ℕ, Summable (fun n => a n * w ^ (j * (n + 1))) := by
    intro j
    refine Summable.of_norm_bounded hgeo fun n => ?_
    rw [norm_mul, norm_pow, hw1, one_pow, mul_one]
    exact hbound n
  have hsuma : Summable a := Summable.of_norm_bounded hgeo hbound
  -- right side
  rw [← Complex.exp_sum]
  simp_rw [hrew]
  rw [← Summable.tsum_finsetSum (fun j _ => hsumj j)]
  have hinner : ∀ n : ℕ, ∑ j ∈ Finset.range r, a n * w ^ (j * (n + 1)) =
      if r ∣ n + 1 then (r : ℂ) * a n else 0 := by
    intro n
    have e : ∀ j : ℕ, a n * w ^ (j * (n + 1)) = a n * (w ^ (n + 1)) ^ j := by
      intro j; rw [mul_comm j, pow_mul]
    simp_rw [e]
    rw [← Finset.mul_sum]
    by_cases h : r ∣ n + 1
    · have h1 : w ^ (n + 1) = 1 := (hprim.pow_eq_one_iff_dvd _).2 h
      rw [if_pos h]
      simp [h1, mul_comm]
    · have h1 : w ^ (n + 1) ≠ 1 := fun h' => h ((hprim.pow_eq_one_iff_dvd _).1 h')
      rw [if_neg h, geom_sum_eq h1]
      have : (w ^ (n + 1)) ^ r = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      rw [this]
      simp
  simp_rw [hinner]
  congr 1
  let g : ℕ → ℕ := fun m => r * (m + 1) - 1
  have hgm : ∀ m, g m + 1 = r * (m + 1) := by
    intro m
    have : 0 < r * (m + 1) := Nat.mul_pos hr (Nat.succ_pos m)
    simp only [g]
    omega
  have hginj : Function.Injective g := by
    intro m1 m2 h
    have h1 := hgm m1
    have h2 := hgm m2
    rw [h] at h1
    have : r * (m1 + 1) = r * (m2 + 1) := by rw [← h1, h2]
    have := Nat.eq_of_mul_eq_mul_left hr this
    omega
  have hsupp : Function.support (fun n : ℕ => if r ∣ n + 1 then (r : ℂ) * a n else 0) ⊆
      Set.range g := by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    by_cases h : r ∣ n + 1
    · obtain ⟨c, hc⟩ := h
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0] at hc; omega
        · exact h0
      refine ⟨c - 1, ?_⟩
      have : c - 1 + 1 = c := by omega
      simp only [g, this]
      omega
    · exact absurd (if_neg h) hn
  rw [← hginj.tsum_eq hsupp]
  refine tsum_congr fun m => ?_
  have hd : r ∣ g m + 1 := ⟨m + 1, hgm m⟩
  rw [if_pos hd]
  exact (term_eq p r hr N s m (g m) (hgm m)).symm

theorem OMA.solution : type_of% @OMA.S_mo_224035.main := by
  intro p _ r hr k ι f s hs
  exact abstract_id p (Fact.out) r hr k (ptCount p f) (card_bound p f) s hs
