import OMAReductions.R_Schanuel_schanuel_conjecture_R1

-- Step Schanuel.schanuel_conjecture.R1.H1: hypothesis H1 of reduction Schanuel.schanuel_conjecture.R1
-- Credit: @ryanchard

open IntermediateField
open scoped Real Complex

/-- A positive integer dilation making a finite tuple of distinct nonzero complex numbers
1-separated. -/
lemma schH1_dilate (n : ℕ) (z : Fin n → ℂ) (h0 : ∀ i, z i ≠ 0) (hinj : Function.Injective z) :
    ∃ m : ℕ, 0 < m ∧ (∀ i, 1 ≤ (m : ℝ) * ‖z i‖) ∧
      (∀ i j, i ≠ j → 1 ≤ (m : ℝ) * ‖z i - z j‖) := by
  set c : ℝ := (∑ i, 1 / ‖z i‖) + ∑ i, ∑ j, (if i = j then 0 else 1 / ‖z i - z j‖) with hc
  have hA : ∀ i, 1 / ‖z i‖ ≤ ∑ i, 1 / ‖z i‖ := fun i =>
    Finset.single_le_sum (f := fun i => 1 / ‖z i‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  have hB0 : 0 ≤ ∑ i, 1 / ‖z i‖ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hterm : ∀ i j, 0 ≤ (if i = j then (0 : ℝ) else 1 / ‖z i - z j‖) := by
    intro i j
    split_ifs <;> positivity
  have hC0 : 0 ≤ ∑ i, ∑ j, (if i = j then (0 : ℝ) else 1 / ‖z i - z j‖) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hterm i j))
  have hD : ∀ i j, (if i = j then (0 : ℝ) else 1 / ‖z i - z j‖) ≤
      ∑ i, ∑ j, (if i = j then (0 : ℝ) else 1 / ‖z i - z j‖) := by
    intro i j
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => ∑ j, (if i = j then (0 : ℝ) else 1 / ‖z i - z j‖))
      (fun i _ => Finset.sum_nonneg (fun j _ => hterm i j)) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => (if i = j then (0 : ℝ) else 1 / ‖z i - z j‖))
      (fun j _ => hterm i j) (Finset.mem_univ j)
  have hcm : c ≤ ((⌈c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil c]
  have key : ∀ x : ℝ, 0 < x → 1 / x ≤ c → 1 ≤ ((⌈c⌉₊ + 1 : ℕ) : ℝ) * x := by
    intro x hx hle
    have h1 : 1 / x ≤ ((⌈c⌉₊ + 1 : ℕ) : ℝ) := le_trans hle hcm
    rw [div_le_iff₀ hx] at h1
    exact h1
  refine ⟨⌈c⌉₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · intro i
    exact key _ (norm_pos_iff.mpr (h0 i)) (by linarith [hA i])
  · intro i j hij
    have hne : z i - z j ≠ 0 := sub_ne_zero.mpr (fun e => hij (hinj e))
    apply key _ (norm_pos_iff.mpr hne)
    have := hD i j
    rw [if_neg hij] at this
    linarith

theorem OMA.solution : OMA.R_Schanuel_schanuel_conjecture_R1.H1 := by
  intro h n z hz
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  obtain ⟨m, hm, hm1, hm2⟩ := schH1_dilate n z (fun i => hz.ne_zero i) hz.injective
  set w : Fin n → ℂ := fun i => (m : ℂ) * z i with hw
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hwlin : LinearIndependent ℚ w := by
    have := hz.units_smul (fun _ => Units.mk0 (m : ℚ) hmq)
    convert this using 1
    funext i
    simp [hw, Rat.smul_def]
  have hnorm : ∀ i, 1 ≤ ‖w i‖ := by
    intro i
    simp only [hw, norm_mul, Complex.norm_natCast]
    exact hm1 i
  have hsep : ∀ i j, i ≠ j → 1 ≤ ‖w i - w j‖ := by
    intro i j hij
    simp only [hw, ← mul_sub, norm_mul, Complex.norm_natCast]
    exact hm2 i j hij
  obtain ⟨t, ht, hti⟩ := h n w hn hwlin hnorm hsep
  set L := adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) with hL
  have hzL : ∀ i, z i ∈ L := fun i => subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)
  have hezL : ∀ i, Complex.exp (z i) ∈ L := fun i => subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)
  have hle : adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w)) ≤ L := by
    rw [adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact mul_mem (IntermediateField.natCast_mem L m) (hzL i)
    · show Complex.exp ((m : ℂ) * z i) ∈ L
      rw [Complex.exp_nat_mul]
      exact pow_mem (hezL i) m
  let t' : Fin n → L := fun i => ⟨t i, hle (ht i)⟩
  have ht' : AlgebraicIndependent ℚ t' := by
    apply AlgebraicIndependent.of_comp L.val
    exact hti
  have := ht'.cardinalMk_le_trdeg
  simpa using this
