import OMAStatements.S_mo_131975

-- Disproof of mo-131975 as formalized.
-- Credit: @richardhazinski-create
-- The statement allows an arbitrary f : ℝ → ℝ, but the hypothesis only sees f at the
-- rational grid points i/(N+m). Take f = indicator of the irrationals: every divided
-- difference vanishes, a polynomial agreeing with f on [0,1] vanishes at all 1/(k+1),
-- so it is 0, yet f(√2 - 1) = 1.


namespace OMA.Mo131975Proof
open OMA.S_mo_131975

theorem dd_zero (f nodes : ℕ → ℝ) (hf : ∀ i, f i = 0) : ∀ n i, dividedDifference f nodes n i = 0
  | 0, i => by simp [dividedDifference, hf]
  | n + 1, i => by simp [dividedDifference, dd_zero f nodes hf n]

open Classical in
noncomputable def g (x : ℝ) : ℝ := if Irrational x then 1 else 0

theorem disproof : ¬ (type_of% @OMA.S_mo_131975.main) := by
  intro h
  obtain ⟨p, -, hp⟩ := h 0 g (fun m _ => dd_zero _ _ (fun i => by
    simp [g]) _ _)
  have hzero : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (1 : ℝ) / (k + 1))
    · intro a b hab
      simp only [one_div, inv_inj] at hab
      exact_mod_cast add_right_cancel hab
    · intro k
      have hk : (0:ℝ) < k + 1 := by positivity
      have hmem : (1 : ℝ) / (k + 1) ∈ Set.Icc (0:ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hk]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      show Polynomial.IsRoot p _
      rw [Polynomial.IsRoot.def, hp _ hmem]
      simp [g]
  have hirr : Irrational (Real.sqrt 2 - 1) := by
    have := Irrational.sub_intCast irrational_sqrt_two 1
    simpa using this
  have h1 : Real.sqrt 2 - 1 ∈ Set.Icc (0:ℝ) 1 := by
    have h2 : (1:ℝ) ≤ Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    have h3 : Real.sqrt 2 ≤ 2 := by
      rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    constructor <;> linarith
  have := hp _ h1
  rw [hzero] at this
  simp [g, hirr] at this

end OMA.Mo131975Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131975.main) := OMA.Mo131975Proof.disproof
