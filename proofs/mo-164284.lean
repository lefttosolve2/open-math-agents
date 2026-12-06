import OMAStatements.S_mo_164284

namespace OMA.X_mo_164284
open OMA.S_mo_164284 Filter Topology MeasureTheory

/-- The rank one kernel of the projection onto the n-th Fourier mode. -/
noncomputable def K (n : ℕ) (x y : Torus) : ℂ := fourier (n : ℤ) x * fourier (-(n : ℤ)) y

/-- The projection onto the n-th Fourier coefficient. -/
def P (n : ℕ) (a : ℤ → ℂ) : ℤ → ℂ := fun k => if k = (n : ℤ) then a n else 0

lemma energy_nonneg (s : ℝ) (a : ℤ → ℂ) (k : ℤ) : 0 ≤ energy s a k := by
  unfold energy
  apply mul_nonneg
  · exact Real.rpow_nonneg (by positivity) s
  · positivity

lemma energy_P (s : ℝ) (a : ℤ → ℂ) (n : ℕ) (k : ℤ) :
    energy s (P n a) k = if k = (n : ℤ) then energy s a n else 0 := by
  unfold energy P
  by_cases h : k = (n : ℤ)
  · subst h; simp
  · simp [h]

lemma summable_P (s : ℝ) (a : ℤ → ℂ) (n : ℕ) : Summable (energy s (P n a)) := by
  apply summable_of_ne_finset_zero (s := {(n : ℤ)})
  intro k hk
  rw [energy_P]
  simp only [Finset.mem_singleton] at hk
  simp [hk]

lemma normSq_P (s : ℝ) (a : ℤ → ℂ) (n : ℕ) : normSq s (P n a) = energy s a n := by
  unfold normSq
  rw [tsum_eq_single (n : ℤ)]
  · rw [energy_P]; simp
  · intro k hk
    rw [energy_P]; simp [hk]

lemma kernelOp_K (n : ℕ) (u : Torus → ℂ) :
    kernelOp (K n) u = fun x => fourierCoeff u n • fourier (n : ℤ) x := by
  funext x
  unfold kernelOp K fourierCoeff
  simp only [smul_eq_mul]
  rw [mul_comm, ← integral_const_mul]
  congr 1
  funext y
  ring

end OMA.X_mo_164284

open OMA.S_mo_164284 OMA.X_mo_164284 Filter Topology MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_164284.main := by
  refine ⟨K, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold K
    simp only [fourier_coe_apply]
    have h1 : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (z.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (z.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact (((contDiff_const.mul h1).div_const _).cexp).mul
      (((contDiff_const.mul h2).div_const _).cexp)
  · intro n u
    rw [kernelOp_K]
    funext k
    have := fourierCoeff.const_smul (fourier (n : ℤ) : Torus → ℂ) (fourierCoeff u n) k
    rw [show (fun x => fourierCoeff u n • fourier (n : ℤ) x) = fourierCoeff u n • (fourier (n : ℤ) : Torus → ℂ) from rfl]
    rw [this, fourierCoeff_fourier]
    unfold P
    by_cases h : k = (n : ℤ)
    · subst h; simp
    · simp [h]
  · intro n s a ha
    refine ⟨summable_P s a n, ?_⟩
    rw [normSq_P]
    unfold normSq
    exact ha.le_tsum (n : ℤ) (fun j _ => energy_nonneg s a j)
  · intro s a ha
    simp only [normSq_P]
    have h1 : Summable (fun n : ℕ => energy s a (n : ℤ)) :=
      ha.comp_injective Nat.cast_injective
    exact h1.tendsto_atTop_zero
  · have h : ∀ n, K n 0 0 = 1 := by
      intro n
      unfold K
      rw [fourier_eval_zero, fourier_eval_zero, mul_one]
    simp only [h]
    intro hc
    have := tendsto_nhds_unique hc tendsto_const_nhds
    norm_num at this
