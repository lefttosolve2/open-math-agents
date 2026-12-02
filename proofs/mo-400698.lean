import OMAStatements.S_mo_400698

-- Problem: Eigenvalue perturbation under sparse perturbations (mo-400698)
-- Upstream: formal-conjectures statements/mo-400698.lean:0 (declaration OMA.S_mo_400698.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Refutation. Take n = s^2 + s + 1, A = the star graph with centre 0 and B = a loop at the centre.
-- Every eigenvalue of A is 0 or squares to s^2 + s, so radius A <= s + 1/2, while s + 1 is an
-- eigenvalue of A + B (eigenvector: s + 1 at the centre, 1 elsewhere) and bounds its spectrum.
-- So the gap is at least 1/2 for every s, which no bound of the form C * t / n can absorb.

open Matrix

namespace MO400698

/-- Star with centre `c`, and the value `d` on the centre loop. -/
def starM (n : ℕ) (c : Fin n) (d : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = c then (if j = c then d else 1) else (if j = c then 1 else 0)

/-- The single loop at `c`. -/
def loopM (n : ℕ) (c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = c ∧ j = c then 1 else 0

/-- Complex version of `starM`. -/
def starC (n : ℕ) (c : Fin n) (d : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = c then (if j = c then d else 1) else (if j = c then 1 else 0)

lemma star_map (n : ℕ) (c : Fin n) (d : ℝ) :
    (starM n c d).map Complex.ofReal = starC n c (d : ℂ) := by
  ext i j
  simp only [Matrix.map_apply, starM, starC]
  by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]

lemma star_add_loop (n : ℕ) (c : Fin n) : starM n c 0 + loopM n c = starM n c 1 := by
  ext i j
  simp only [Matrix.add_apply, starM, loopM]
  by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]

lemma star_binary (n : ℕ) (c : Fin n) : OMA.S_mo_400698.binary (starM n c 0) := by
  intro i j
  simp only [starM]
  by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]

lemma loop_binary (n : ℕ) (c : Fin n) : OMA.S_mo_400698.binary (loopM n c) := by
  intro i j
  simp only [loopM]
  by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]

lemma loop_disj (n : ℕ) (c : Fin n) :
    ∀ i j, loopM n c i j = 1 → starM n c 0 i j = 0 := by
  intro i j h
  simp only [loopM] at h
  by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj, starM] at h ⊢

lemma loop_card (n : ℕ) (c : Fin n) :
    Set.ncard {ij : Fin n × Fin n | loopM n c ij.1 ij.2 = 1} ≤ 1 := by
  have hset : {ij : Fin n × Fin n | loopM n c ij.1 ij.2 = 1} = {(c, c)} := by
    ext ⟨i, j⟩
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq, loopM]
    by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]
  rw [hset, Set.ncard_singleton]

lemma star_irr {n : ℕ} (c k : Fin n) (hk : k ≠ c) (d : ℝ) (hd : 0 ≤ d) :
    (starM n c d).IsIrreducible := by
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [starM]
    by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj, hd]
  · letI : Quiver (Fin n) := toQuiver (starM n c d)
    have hout : ∀ j, j ≠ c → 0 < starM n c d c j := by
      intro j hj
      simp [starM, hj]
    have hinn : ∀ j, j ≠ c → 0 < starM n c d j c := by
      intro j hj
      simp [starM, hj]
    intro i j
    by_cases hi : i = c
    · by_cases hj : j = c
      · rw [hi, hj]
        exact ⟨(Quiver.Path.nil.cons (PLift.up (hout k hk))).cons (PLift.up (hinn k hk)),
          by simp⟩
      · rw [hi]
        exact ⟨Quiver.Path.nil.cons (PLift.up (hout j hj)), by simp⟩
    · by_cases hj : j = c
      · rw [hj]
        exact ⟨Quiver.Path.nil.cons (PLift.up (hinn i hi)), by simp⟩
      · exact ⟨(Quiver.Path.nil.cons (PLift.up (hinn i hi))).cons (PLift.up (hout j hj)),
          by simp⟩

lemma exists_eigvec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (h : μ ∈ spectrum ℂ M) : ∃ x : Fin n → ℂ, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  rw [← Matrix.spectrum_toLin' M] at h
  have h2 := Module.End.HasEigenvalue.of_mem_spectrum h
  obtain ⟨v, hv⟩ := h2.exists_hasEigenvector
  refine ⟨v, hv.2, ?_⟩
  have h3 := hv.apply_eq_smul
  rwa [Matrix.toLin'_apply] at h3

lemma mem_spec_of_eigvec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (x : Fin n → ℂ) (hx : x ≠ 0) (h : M *ᵥ x = μ • x) : μ ∈ spectrum ℂ M := by
  rw [← Matrix.spectrum_toLin' M]
  apply Module.End.HasEigenvalue.mem_spectrum
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨?_, hx⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact h

lemma sum_ite_one {n : ℕ} (c : Fin n) (a : ℂ) :
    ∑ j : Fin n, (if j = c then a else 1) = (a - 1) + (n : ℂ) := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if j = c then a else (1 : ℂ)) = (if j = c then a - 1 else 0) + 1 := by
    intro j _
    by_cases hj : j = c <;> simp [hj]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma star_eig {n : ℕ} (c : Fin n) (d μ : ℂ) (x : Fin n → ℂ) (hx : x ≠ 0)
    (h : starC n c d *ᵥ x = μ • x) : μ = 0 ∨ μ ^ 2 = d * μ + ((n : ℂ) - 1) := by
  have hk : ∀ k, k ≠ c → x c = μ * x k := by
    intro k hkc
    have h1 := congrFun h k
    simpa [Matrix.mulVec, dotProduct, starC, hkc] using h1
  have hc : ∑ j, (if j = c then d else 1) * x j = μ * x c := by
    have h1 := congrFun h c
    simpa [Matrix.mulVec, dotProduct, starC] using h1
  by_cases hxc : x c = 0
  · left
    by_contra hμ
    apply hx
    funext k
    by_cases hkc : k = c
    · rw [hkc, hxc]
      rfl
    · have h1 := hk k hkc
      rw [hxc] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hμ
      · rw [h2]
        rfl
  · right
    have h2 : μ * (μ * x c) = (d * μ + ((n : ℂ) - 1)) * x c := by
      rw [← hc, Finset.mul_sum]
      have h3 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          μ * ((if j = c then d else 1) * x j)
            = (if j = c then (d * μ - 1) * x c else 0) + x c := by
        intro j _
        by_cases hj : j = c
        · rw [hj]
          simp only [if_true]
          ring
        · simp only [hj, if_false]
          rw [hk j hj]
          ring
      rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have h3 : (μ ^ 2 - (d * μ + ((n : ℂ) - 1))) * x c = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linear_combination h4
    · exact absurd h4 hxc

lemma specRad_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r : ℝ)
    (h : ∀ μ ∈ spectrum ℂ M, ‖μ‖ ≤ r) : spectralRadius ℂ M ≤ ENNReal.ofReal r := by
  unfold spectralRadius
  refine iSup₂_le fun μ hμ => ?_
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  exact ENNReal.ofReal_le_ofReal (h μ hμ)

lemma norm_succ (s : ℕ) : ‖(s : ℂ) + 1‖ = (s : ℝ) + 1 := by
  have h : (s : ℂ) + 1 = ((s + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_natCast]
  push_cast
  ring

lemma radius_star_zero (s : ℕ) :
    OMA.S_mo_400698.radius (starM (s * s + s + 1) 0 0) ≤ (s : ℝ) + 1 / 2 := by
  unfold OMA.S_mo_400698.radius
  rw [star_map, Complex.ofReal_zero]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply specRad_le
  intro μ hμ
  obtain ⟨x, hx, hxe⟩ := exists_eigvec _ _ hμ
  rcases star_eig _ _ _ x hx hxe with h1 | h2
  · rw [h1, norm_zero]
    positivity
  · have h3 : μ ^ 2 = ((s * s + s : ℕ) : ℂ) := by
      rw [h2]
      push_cast
      ring
    have h4 : ‖μ‖ ^ 2 = (s : ℝ) * s + s := by
      rw [← norm_pow, h3, Complex.norm_natCast]
      push_cast
      ring
    by_contra hh
    rw [not_le] at hh
    have h5 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith [mul_pos (sub_pos.mpr hh) (sub_pos.mpr hh), norm_nonneg μ]

lemma radius_star_one (s : ℕ) :
    (s : ℝ) + 1 ≤ OMA.S_mo_400698.radius (starM (s * s + s + 1) 0 1) := by
  unfold OMA.S_mo_400698.radius
  rw [star_map, Complex.ofReal_one]
  have hle : spectralRadius ℂ (starC (s * s + s + 1) 0 1) ≤ ENNReal.ofReal ((s : ℝ) + 1) := by
    apply specRad_le
    intro μ hμ
    obtain ⟨x, hx, hxe⟩ := exists_eigvec _ _ hμ
    rcases star_eig _ _ _ x hx hxe with h1 | h2
    · rw [h1, norm_zero]
      positivity
    · have h3 : (μ - ((s : ℂ) + 1)) * (μ + (s : ℂ)) = 0 := by
        push_cast at h2
        linear_combination h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · rw [sub_eq_zero.mp h4, norm_succ]
      · rw [eq_neg_of_add_eq_zero_left h4, norm_neg, Complex.norm_natCast]
        linarith
  have hmem : ((s : ℂ) + 1) ∈ spectrum ℂ (starC (s * s + s + 1) 0 1) := by
    apply mem_spec_of_eigvec _ _ (fun i => if i = 0 then (s : ℂ) + 1 else 1)
    · intro h0
      have h1 := congrFun h0 0
      simp only [if_true, Pi.zero_apply] at h1
      have h2 := norm_succ s
      rw [h1, norm_zero] at h2
      have h5 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith
    · funext i
      by_cases hi : i = 0
      · simp only [Matrix.mulVec, dotProduct, starC, hi, if_true, Pi.smul_apply, smul_eq_mul,
          ite_self, one_mul]
        rw [sum_ite_one]
        push_cast
        ring
      · have hrow : ∀ j : Fin (s * s + s + 1),
            starC (s * s + s + 1) 0 1 i j * (if j = 0 then (s : ℂ) + 1 else 1)
              = if j = 0 then (s : ℂ) + 1 else 0 := by
          intro j
          by_cases hj : j = 0 <;> simp [starC, hi, hj]
        have hsum : ∑ j, starC (s * s + s + 1) 0 1 i j * (if j = 0 then (s : ℂ) + 1 else 1)
            = (s : ℂ) + 1 :=
          (Finset.sum_congr rfl (fun j _ => hrow j)).trans (by simp)
        simpa [Matrix.mulVec, dotProduct, hi] using hsum
  have hge : ((‖(s : ℂ) + 1‖₊ : NNReal) : ENNReal) ≤ spectralRadius ℂ (starC (s * s + s + 1) 0 1) := by
    unfold spectralRadius
    exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (starC (s * s + s + 1) 0 1)) =>
      ((‖k‖₊ : NNReal) : ENNReal)) _ hmem
  have hfin : spectralRadius ℂ (starC (s * s + s + 1) 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have h6 := ENNReal.toReal_mono hfin hge
  rw [ENNReal.coe_toReal, coe_nnnorm, norm_succ] at h6
  exact h6

lemma last_ne (s : ℕ) (hs : 1 ≤ s) : Fin.last (s * s + s) ≠ (0 : Fin (s * s + s + 1)) := by
  intro h
  have h1 := congrArg Fin.val h
  rw [Fin.val_last, Fin.val_zero] at h1
  nlinarith

end MO400698

open MO400698 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400698.main) := by
  intro H
  obtain ⟨C, N, hC, h⟩ := H 1
  obtain ⟨s, hs⟩ := exists_nat_gt (max (N : ℝ) (2 * C))
  have hsN : (N : ℝ) < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hsC : 2 * C < s := lt_of_le_of_lt (le_max_right _ _) hs
  have hNs : N < s := by exact_mod_cast hsN
  have hs1 : 1 ≤ s := by omega
  have hn : N ≤ s * s + s + 1 := by nlinarith
  have key := h (s * s + s + 1) hn (starM _ 0 0) (loopM _ 0) (star_binary _ _) (loop_binary _ _)
    (star_irr 0 (Fin.last _) (last_ne s hs1) 0 le_rfl)
    (by rw [star_add_loop]; exact star_irr 0 (Fin.last _) (last_ne s hs1) 1 zero_le_one)
    (loop_disj _ _) (loop_card _ _)
  rw [star_add_loop] at key
  have h1 := radius_star_one s
  have h0 := radius_star_zero s
  have hpos : (0 : ℝ) < ((s * s + s + 1 : ℕ) : ℝ) := by positivity
  have hlt : C * ((1 : ℕ) : ℝ) / ((s * s + s + 1 : ℕ) : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hpos]
    push_cast
    nlinarith [mul_self_nonneg (s : ℝ)]
  have h2 := (abs_le.mp key).2
  linarith
