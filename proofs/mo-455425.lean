import OMAStatements.S_mo_455425

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · exact (Equiv.addRight (1 : ℝ)).bijective
  let f : ℝ → ℝ := fun x => x ^ 101 + x ^ 3 + 17
  change Function.Bijective f
  have h101 : Odd (101 : ℕ) := by decide
  have h3 : Odd (3 : ℕ) := by decide
  have hmono : StrictMono f :=
    ((h101.strictMono_pow (R := ℝ)).add h3.strictMono_pow).add_const 17
  refine ⟨hmono.injective, ?_⟩
  intro y
  let a := |y - 17| + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith [abs_nonneg (y - 17)]
  have hap : 0 ≤ a := by linarith
  have hp : a ≤ a ^ 101 := by
    simpa only [pow_one] using (pow_le_pow_right₀ ha (show 1 ≤ (101 : ℕ) by decide))
  have hn : 0 ≤ a ^ 3 := pow_nonneg hap _
  have hneg : f (-a) = -(a ^ 101) - a ^ 3 + 17 := by
    simp only [f, h101.neg_pow, h3.neg_pow]
    ring
  have hlow : f (-a) ≤ y := by
    rw [hneg]
    dsimp [a] at hp ⊢
    linarith [neg_abs_le (y - 17)]
  have hhigh : y ≤ f a := by
    dsimp [f, a] at hp ⊢
    linarith [le_abs_self (y - 17)]
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -a ≤ a by linarith)
    hc.continuousOn ⟨hlow, hhigh⟩
  exact ⟨x, hx⟩
