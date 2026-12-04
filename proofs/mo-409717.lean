import OMAStatements.S_mo_409717

open Filter
open scoped Topology

namespace OMA.Mo409717Counterexample

open OMA.S_mo_409717

private abbrev Point := Fin 2 → ℂ

private noncomputable def divisor : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0

private noncomputable def f (z : Point) : ℂ :=
  (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z 1) - 1) *
    Complex.exp (1 / z 0)

private lemma divisor_eval (z : Point) : MvPolynomial.eval z divisor = z 0 := by
  simp [divisor]

private lemma divisor_irreducible : Irreducible divisor := by
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ 1)).mp
  change Irreducible (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.X 0))
  rw [MvPolynomial.finSuccEquiv_X_zero]
  exact Polynomial.irreducible_X

private lemma analytic_off_divisor : AnalyticOnNhd ℂ f (offZero divisor) := by
  intro z hz
  have h₀ : z 0 ≠ 0 := by simpa only [offZero, Set.mem_ofPred_eq, divisor_eval] using hz
  have coord (i : Fin 2) : AnalyticAt ℂ (fun w : Point => w i) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z
  have phase : AnalyticAt ℂ (fun w : Point => 2 * (Real.pi : ℂ) * Complex.I * w 1) z :=
    analyticAt_const.mul (coord 1)
  have reciprocal : AnalyticAt ℂ (fun w : Point => 1 / w 0) z :=
    analyticAt_const.fun_div (coord 0) h₀
  exact (phase.cexp'.sub analyticAt_const).mul reciprocal.cexp'

-- A nonempty principal open on the divisor meets every injectively indexed family.
private lemma find_slice (b : MvPolynomial (Fin 2) ℂ)
    (hb : ∃ z : Point, MvPolynomial.eval z divisor = 0 ∧ z ∈ offZero b)
    (a : ℕ → ℂ) (ha : Function.Injective a) :
    ∃ m : ℕ, (![0, a m] : Point) ∈ offZero b := by
  classical
  let B : Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] b
  have eval_B (y : ℂ) : B.eval y = MvPolynomial.eval ![0, y] b := by
    change Polynomial.evalRingHom y (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] b) = _
    rw [MvPolynomial.map_eval₂Hom]
    change MvPolynomial.eval₂Hom _ _ b = MvPolynomial.eval₂Hom (RingHom.id ℂ) ![0, y] b
    refine MvPolynomial.eval₂Hom_congr ?_ ?_ rfl
    · ext r
      simp
    · funext i
      fin_cases i <;> simp
  have hB : B ≠ 0 := by
    obtain ⟨z, hz, hz'⟩ := hb
    have hz₀ : z 0 = 0 := (divisor_eval z).symm.trans hz
    have hrepr : (![0, z 1] : Point) = z := by
      funext i
      fin_cases i <;> simp [hz₀]
    intro h
    apply hz'
    rw [← hrepr, ← eval_B, h, Polynomial.eval_zero]
  by_contra! h
  apply (Set.infinite_range_of_injective ha)
  refine ((B.roots.toFinset).finite_toSet).subset ?_
  rintro _ ⟨m, rfl⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hB).mpr
  exact (eval_B (a m)).trans (by simpa only [offZero, Set.mem_ofPred_eq, not_not] using h m)

private lemma exp_at_nat (m : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) = 1 := by
  rw [mul_comm]
  exact Complex.exp_nat_mul_two_pi_mul_I m

private lemma exp_at_half (m : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) + 1 / 2)) = -1 := by
  rw [mul_add, Complex.exp_add, exp_at_nat, one_mul]
  convert Complex.exp_pi_mul_I using 2
  ring

-- Even after multiplication by s to one extra power, the norm stays bounded below.
private lemma growth (k : ℕ) {s : ℝ} (hs : 0 < s) :
    2 / ((k + 1).factorial : ℝ) ≤ s * (s ^ k * (2 * Real.exp (1 / s))) := by
  have h := Real.pow_div_factorial_le_exp (1 / s) (by positivity) (k + 1)
  have hcancel : s * s ^ k * (1 / s) ^ (k + 1) = 1 := by
    rw [← pow_succ', ← mul_pow, mul_one_div_cancel (ne_of_gt hs), one_pow]
  calc
    2 / ((k + 1).factorial : ℝ) =
        (s * s ^ k * (1 / s) ^ (k + 1)) * (2 / ((k + 1).factorial : ℝ)) := by
          rw [hcancel, one_mul]
    _ = (s * s ^ k * 2) * ((1 / s) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
    _ ≤ (s * s ^ k * 2) * Real.exp (1 / s) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private lemma no_extension (k m : ℕ) :
    ¬ extendsNear divisor divisor f k ![0, (m : ℂ) + 1 / 2] := by
  rintro ⟨F, hF, heq⟩
  let y : ℂ := (m : ℂ) + 1 / 2
  let path (s : ℝ) : Point := ![(s : ℂ), y]
  let right : Filter ℝ := 𝓝[>] 0
  have : right.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hpos : ∀ᶠ s in right, 0 < s := self_mem_nhdsWithin
  have hpath_cont : Continuous path := by
    apply continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_ofReal
    · exact continuous_const
  have hpath_nhds : Tendsto path right (𝓝 (![0, y] : Point)) := by
    have hle : right ≤ 𝓝 0 := nhdsWithin_le_nhds
    have ht := (hpath_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left hle
    simpa [path] using ht
  have hpath : Tendsto path right (𝓝[offZero divisor] (![0, y] : Point)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpath_nhds ?_
    filter_upwards [hpos] with s hs
    simpa [offZero, divisor_eval, path] using ne_of_gt hs
  have hsmall : Tendsto (fun s : ℝ => s * ‖F (path s)‖) right (𝓝 0) := by
    have hs : Tendsto (fun s : ℝ => s) right (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul, Function.comp_apply] using hs.mul (hF.continuousAt.tendsto.comp hpath_nhds).norm
  have hlarge : ∀ᶠ s in right, 2 / ((k + 1).factorial : ℝ) ≤ s * ‖F (path s)‖ := by
    filter_upwards [hpos, hpath.eventually heq] with s hs he
    change MvPolynomial.eval (path s) divisor ^ k * f (path s) = F (path s) at he
    rw [← he, divisor_eval]
    have hf : f (path s) = (-2 : ℂ) * Complex.exp ((1 / s : ℝ) : ℂ) := by
      simp only [f, path, Matrix.cons_val_one, Matrix.cons_val_zero, y,
        exp_at_half, Complex.ofReal_div, Complex.ofReal_one]
      ring
    rw [hf, norm_mul, norm_pow, norm_mul, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa [path, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, Complex.norm_two]
      using growth k hs
  have hbound := le_of_tendsto_of_tendsto tendsto_const_nhds hsmall hlarge
  exact (not_le_of_gt (by positivity : 0 < (2 : ℝ) / (k + 1).factorial)) hbound

private lemma no_uniform_extension :
    ¬ ∃ k : ℕ, generalOn divisor (extendsNear divisor divisor f k) := by
  rintro ⟨k, b, hb, h⟩
  obtain ⟨m, hm⟩ := find_slice b hb (fun m => (m : ℂ) + 1 / 2)
    (fun i j hij => Nat.cast_injective (add_right_cancel hij))
  exact no_extension k m (h _ (by simp [divisor_eval]) hm)

private lemma meromorphic_slice (m : ℕ) :
    MeromorphicAt (fun t : ℂ => f ((![0, (m : ℂ)] : Point) + t • ![1, 0])) 0 := by
  have h : (fun t : ℂ => f ((![0, (m : ℂ)] : Point) + t • ![1, 0])) = fun _ => 0 := by
    funext t
    have hs : ((![0, (m : ℂ)] + t • ![1, 0] : Point) 1) = (m : ℂ) := by
      simp [Pi.add_apply, smul_eq_mul]
    rw [f, hs, exp_at_nat, sub_self, zero_mul]
  rw [h]
  exact analyticAt_const.meromorphicAt

private theorem counterexample : ¬ (type_of% @OMA.S_mo_409717.main) := by
  intro h
  obtain ⟨b, hb, hall⟩ := h 2 (by decide) divisor divisor
    (MvPolynomial.X_ne_zero _) divisor_irreducible (dvd_refl _) f
    analytic_off_divisor no_uniform_extension
  obtain ⟨m, hm⟩ := find_slice b hb (fun m => (m : ℂ)) Nat.cast_injective
  have hv : (![1, 0] : Point) ≠ 0 := by
    intro he
    have h₀ := congrFun he 0
    simp at h₀
  have ht : ∃ t : ℂ, (![0, (m : ℂ)] : Point) + t • ![1, 0] ∈ offZero divisor := by
    refine ⟨1, ?_⟩
    simp [offZero, divisor_eval]
  exact hall _ (by simp [divisor_eval]) hm _ hv ht (meromorphic_slice m)

end OMA.Mo409717Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409717.main) :=
  OMA.Mo409717Counterexample.counterexample
