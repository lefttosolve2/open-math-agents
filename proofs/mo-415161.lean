import OMAStatements.S_mo_415161

open OMA.S_mo_415161

section Schur

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma bump_mul_zero (a b : ℝ) (hab : a < b) (x : ℝ) :
    max 0 ((b - a) / 3 - |x - a|) * max 0 ((b - a) / 3 - |x - b|) = 0 := by
  by_cases h : (b - a) / 3 - |x - a| ≤ 0
  · rw [max_eq_left h]; simp
  · push Not at h
    have h2 : (b - a) / 3 - |x - b| ≤ 0 := by
      have h3 := abs_sub_abs_le_abs_sub (b - a) (x - a)
      have h4 : |b - a| = b - a := abs_of_pos (by linarith)
      have h5 : |x - b| ≥ |b - a| - |x - a| := by
        have : |(b - a) - (x - a)| = |x - b| := by
          rw [← abs_neg]; congr 1; ring
        linarith
      linarith
    rw [max_eq_left h2]; simp

lemma selfadj_scalar [Nontrivial H] (F : Set (H →L[ℂ] H))
    (irr : ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ a ∈ F, ∀ v ∈ K, a v ∈ K) →
      K = ⊥ ∨ K = ⊤)
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (hc : ∀ a ∈ F, R * a = a * R) :
    ∃ c : ℝ, R = algebraMap ℝ (H →L[ℂ] H) c := by
  by_cases h2 : ∃ a ∈ spectrum ℝ R, ∃ b ∈ spectrum ℝ R, a < b
  · exfalso
    obtain ⟨a, ha, b, hb, hab⟩ := h2
    set f : ℝ → ℝ := fun x => max 0 ((b - a) / 3 - |x - a|) with hf
    set g : ℝ → ℝ := fun x => max 0 ((b - a) / 3 - |x - b|) with hg
    have hfc : Continuous f := by fun_prop
    have hgc : Continuous g := by fun_prop
    have hfg : cfc f R * cfc g R = 0 := by
      rw [← cfc_mul f g R hfc.continuousOn hgc.continuousOn]
      have : (fun x => f x * g x) = (0 : ℝ → ℝ) := by
        funext x; exact bump_mul_zero a b hab x
      rw [this, cfc_zero]
    have hfa : f a ≠ 0 := by
      simp only [hf, sub_self, abs_zero, sub_zero]
      have : 0 < (b - a) / 3 := by linarith
      exact (lt_max_of_lt_right this).ne'
    have hgb : g b ≠ 0 := by
      simp only [hg, sub_self, abs_zero, sub_zero]
      have : 0 < (b - a) / 3 := by linarith
      exact (lt_max_of_lt_right this).ne'
    have hA : cfc f R ≠ 0 := by
      intro h0
      rw [← cfc_zero ℝ R, cfc_eq_cfc_iff_eqOn] at h0
      exact hfa (by simpa using h0 ha)
    have hB : cfc g R ≠ 0 := by
      intro h0
      rw [← cfc_zero ℝ R, cfc_eq_cfc_iff_eqOn] at h0
      exact hgb (by simpa using h0 hb)
    set K : Submodule ℂ H := LinearMap.ker (cfc f R).toLinearMap with hK
    have hmem : ∀ v, v ∈ K ↔ cfc f R v = 0 := fun v => LinearMap.mem_ker
    have hcl : IsClosed (K : Set H) := by
      exact ContinuousLinearMap.isClosed_ker (cfc f R)
    have hinv : ∀ c ∈ F, ∀ v ∈ K, c v ∈ K := by
      intro c hcF v hv
      have hcom : cfc f R * c = c * cfc f R := (Commute.cfc_real (hc c hcF) f)
      have hv' : cfc f R v = 0 := (hmem v).1 hv
      rw [hmem]
      have := congrArg (fun m : H →L[ℂ] H => m v) hcom
      change cfc f R (c v) = c (cfc f R v) at this
      rw [this, hv', map_zero]
    rcases irr K hcl hinv with h | h
    · obtain ⟨v, hv⟩ : ∃ v, cfc g R v ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hB (ContinuousLinearMap.ext hcon)
      have : cfc g R v ∈ K := by
        rw [hmem]
        have := congrArg (fun m : H →L[ℂ] H => m v) hfg
        simpa using this
      rw [h] at this
      exact hv (by simpa using this)
    · apply hA
      ext v
      have : v ∈ K := by rw [h]; trivial
      simpa using (hmem v).1 this
  · push Not at h2
    have hne : (spectrum ℝ R).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have h01 : cfc (fun _ : ℝ => (1 : ℝ)) R = cfc (0 : ℝ → ℝ) R := by
        rw [cfc_eq_cfc_iff_eqOn]
        intro x hx
        rw [hne] at hx
        exact absurd hx (Set.notMem_empty x)
      rw [cfc_const_one ℝ R, cfc_zero] at h01
      exact one_ne_zero h01
    obtain ⟨r, hr⟩ := hne
    refine ⟨r, CFC.eq_algebraMap_of_spectrum_subset_singleton R r ?_⟩
    intro x hx
    have h1 := h2 x hx r hr
    have h3 := h2 r hr x hx
    exact le_antisymm h3 h1



lemma schur_complex [Nontrivial H] (F : Set (H →L[ℂ] H))
    (hstar : ∀ a ∈ F, star a ∈ F)
    (irr : ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ a ∈ F, ∀ v ∈ K, a v ∈ K) →
      K = ⊥ ∨ K = ⊤)
    (S : H →L[ℂ] H) (hc : ∀ a ∈ F, S * a = a * S) :
    ∃ c : ℂ, S = c • (1 : H →L[ℂ] H) := by
  have hc' : ∀ a ∈ F, star S * a = a * star S := by
    intro a ha
    have h := hc (star a) (hstar a ha)
    have h2 := congrArg star h
    simpa [star_mul] using h2.symm
  set R1 : H →L[ℂ] H := (1 / 2 : ℂ) • (S + star S) with hR1
  set R2 : H →L[ℂ] H := (-Complex.I / 2 : ℂ) • (S - star S) with hR2
  have hs1 : IsSelfAdjoint R1 := by
    rw [IsSelfAdjoint, hR1, star_smul, star_add, star_star, add_comm]
    simp
  have hs2 : IsSelfAdjoint R2 := by
    rw [IsSelfAdjoint, hR2, star_smul, star_sub, star_star]
    have : star (-Complex.I / 2 : ℂ) = -((-Complex.I / 2 : ℂ)) := by
      simp
      ring
    rw [this, neg_smul, ← smul_neg, neg_sub]
  have hc1 : ∀ a ∈ F, R1 * a = a * R1 := by
    intro a ha
    rw [hR1, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hc a ha, hc' a ha]
  have hc2 : ∀ a ∈ F, R2 * a = a * R2 := by
    intro a ha
    rw [hR2, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hc a ha, hc' a ha]
  obtain ⟨c1, h1⟩ := selfadj_scalar F irr R1 hs1 hc1
  obtain ⟨c2, h2⟩ := selfadj_scalar F irr R2 hs2 hc2
  refine ⟨(c1 : ℂ) + Complex.I * (c2 : ℂ), ?_⟩
  have hS : S = R1 + Complex.I • R2 := by
    rw [hR1, hR2]
    match_scalars <;> first | linear_combination (1/2 : ℂ) * Complex.I_sq | linear_combination (-1/2 : ℂ) * Complex.I_sq
  rw [hS, h1, h2]
  ext v
  simp [Algebra.algebraMap_eq_smul_one, add_smul]
  rw [mul_smul, Complex.coe_smul]

end Schur

section Amp

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Diagonal amplification of an operator to `H^n`. -/
noncomputable def amp (n : ℕ) (a : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => a ∘L PiLp.proj 2 (fun _ : Fin n => H) i)

lemma amp_apply (n : ℕ) (a : H →L[ℂ] H) (x : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    amp n a x i = a (x i) := rfl

lemma amp_inner [CompleteSpace H] (n : ℕ) (a : H →L[ℂ] H) (x y : PiLp 2 (fun _ : Fin n => H)) :
    inner ℂ (amp n a x) y = inner ℂ x (amp n (star a) y) := by
  simp only [PiLp.inner_apply, amp_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- Inclusion of the `j`-th coordinate. -/
noncomputable def sg (n : ℕ) (j : Fin n) : H →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : Fin n => H) j

/-- Projection to the `i`-th coordinate. -/
noncomputable def prj (n : ℕ) (i : Fin n) : PiLp 2 (fun _ : Fin n => H) →L[ℂ] H :=
  PiLp.proj 2 (fun _ : Fin n => H) i

lemma sg_apply (n : ℕ) (j : Fin n) (v : H) (i : Fin n) :
    sg n j v i = if i = j then v else 0 := by
  simp [sg]

lemma sum_sg (n : ℕ) (x : PiLp 2 (fun _ : Fin n => H)) : x = ∑ j, sg n j (x j) := by
  ext i
  simp [sg_apply]

/-- Linear map sending an operator to the tuple of its values on `xi`. -/
noncomputable def phi (n : ℕ) (ξ : Fin n → H) :
    (H →L[ℂ] H) →ₗ[ℂ] PiLp 2 (fun _ : Fin n => H) where
  toFun a := WithLp.toLp 2 (fun i => a (ξ i))
  map_add' a b := by ext i; simp
  map_smul' c a := by ext i; simp

lemma phi_apply (n : ℕ) (ξ : Fin n → H) (a : H →L[ℂ] H) (i : Fin n) :
    phi n ξ a i = a (ξ i) := rfl

lemma amp_phi (n : ℕ) (ξ : Fin n → H) (a b : H →L[ℂ] H) :
    amp n a (phi n ξ b) = phi n ξ (a * b) := by
  ext i
  rfl

theorem density_main [CompleteSpace H] [Nontrivial H] (F : Set (H →L[ℂ] H))
    (hstar : ∀ a ∈ F, star a ∈ F)
    (hmul : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F) (h1 : (1 : H →L[ℂ] H) ∈ F)
    (irr : ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ a ∈ F, ∀ v ∈ K, a v ∈ K) →
      K = ⊥ ∨ K = ⊤)
    (T : H →L[ℂ] H) (n : ℕ) (ξ : Fin n → H) (ε : ℝ) (hε : 0 < ε) :
    ∃ a ∈ Submodule.span ℂ F, ∀ i, ‖a (ξ i) - T (ξ i)‖ < ε := by
  set A : Submodule ℂ (H →L[ℂ] H) := Submodule.span ℂ F with hA
  set K : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) :=
    (A.map (phi n ξ)).topologicalClosure with hK
  have hKc : IsClosed (K : Set (PiLp 2 (fun _ : Fin n => H))) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hKc.completeSpace_coe
  have hAmul : ∀ a ∈ F, ∀ b ∈ A, a * b ∈ A := by
    intro a ha b hb
    have : A.map (LinearMap.mulLeft ℂ a) ≤ A := by
      rw [hA, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨b', hb', rfl⟩
      exact Submodule.subset_span (hmul a ha b' hb')
    exact this ⟨b, hb, rfl⟩
  have hinv : ∀ a ∈ F, ∀ x ∈ K, amp n a x ∈ K := by
    intro a ha
    have hle : ((A.map (phi n ξ) : Submodule ℂ _) : Set _) ⊆ (amp n a) ⁻¹' (K : Set _) := by
      rintro _ ⟨b, hb, rfl⟩
      show amp n a (phi n ξ b) ∈ K
      rw [amp_phi]
      exact Submodule.le_topologicalClosure _ ⟨a * b, hAmul a ha b hb, rfl⟩
    have hcl : IsClosed ((amp n a) ⁻¹' (K : Set _)) := hKc.preimage (amp n a).continuous
    intro x hx
    have h2 : x ∈ (((A.map (phi n ξ)).topologicalClosure : Submodule ℂ _) : Set _) := hx
    rw [Submodule.topologicalClosure_coe] at h2
    exact (closure_minimal hle hcl) h2
  have hinvo : ∀ a ∈ F, ∀ y ∈ Kᗮ, amp n a y ∈ Kᗮ := by
    intro a ha y hy
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro u hu
    have h := amp_inner n (star a) u y
    rw [star_star] at h
    rw [← h]
    exact hy _ (hinv _ (hstar a ha) u hu)
  set P := K.starProjection with hP
  have hPc : ∀ a ∈ F, ∀ x, P (amp n a x) = amp n a (P x) := by
    intro a ha x
    apply Submodule.eq_starProjection_of_mem_orthogonal' (hinv a ha _ (Submodule.starProjection_apply_mem K x))
      (hinvo a ha (x - P x) (Submodule.sub_starProjection_mem_orthogonal x))
    rw [← map_add]
    congr 1
    abel
  have hsg : ∀ (a : H →L[ℂ] H) (j : Fin n) (v : H), sg n j (a v) = amp n a (sg n j v) := by
    intro a j v
    ext k
    rw [amp_apply, sg_apply, sg_apply]
    split_ifs <;> simp
  have hPij : ∀ i j, ∀ a ∈ F,
      (prj n i ∘L P ∘L sg n j) * a =
        a * (prj n i ∘L P ∘L sg n j) := by
    intro i j a ha
    ext v
    change P (sg n j (a v)) i = a (P (sg n j v) i)
    rw [hsg, hPc a ha]
    rfl
  have hsc : ∀ i j, ∃ c : ℂ, (prj n i ∘L P ∘L sg n j) =
      c • (1 : H →L[ℂ] H) := fun i j => schur_complex F hstar irr _ (hPij i j)
  choose c hc using hsc
  have hterm : ∀ i j v, P (sg n j v) i = c i j • v := by
    intro i j v
    have := congrArg (fun m : H →L[ℂ] H => m v) (hc i j)
    exact this
  have hPx : ∀ x i, P x i = ∑ j, c i j • x j := by
    intro x i
    have h : P x i = prj n i (P (∑ j, sg n j (x j))) := by
      rw [← sum_sg]; rfl
    rw [h, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact hterm i j (x j)
  have hTP : ∀ x, amp n T (P x) = P (amp n T x) := by
    intro x
    ext i
    rw [amp_apply, hPx, hPx]
    simp [amp_apply, map_sum]
  have hx0 : phi n ξ 1 ∈ K :=
    Submodule.le_topologicalClosure _ ⟨1, Submodule.subset_span h1, rfl⟩
  have hPx0 : P (phi n ξ 1) = phi n ξ 1 := Submodule.starProjection_eq_self_iff.mpr hx0
  have hy : amp n T (phi n ξ 1) ∈ K := by
    have : amp n T (phi n ξ 1) = P (amp n T (phi n ξ 1)) := by
      rw [← hTP, hPx0]
    rw [this]
    exact Submodule.starProjection_apply_mem K _
  have hy' : amp n T (phi n ξ 1) ∈ (((A.map (phi n ξ)).topologicalClosure : Submodule ℂ _) :
      Set _) := hy
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hy'
  obtain ⟨b, ⟨a, ha, rfl⟩, hb⟩ := hy' ε hε
  refine ⟨a, ha, fun i => ?_⟩
  have h3 := PiLp.norm_apply_le (phi n ξ a - amp n T (phi n ξ 1)) i
  have h4 : (phi n ξ a - amp n T (phi n ξ 1)) i = a (ξ i) - T (ξ i) := by
    simp [amp_apply, phi_apply]
  rw [h4] at h3
  rw [dist_comm, dist_eq_norm] at hb
  exact lt_of_le_of_lt h3 hb

end Amp

theorem OMA.solution : type_of% @OMA.S_mo_415161.main := by
  intro G _ H _ _ _ _ ρ hirr T n ξ ε hε
  refine density_main (Set.range fun g : G => ((ρ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
    ?_ ?_ ?_ ?_ T n ξ ε hε
  · rintro _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    simp only [map_inv]
    rfl
  · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact ⟨g * h, by simp⟩
  · exact ⟨1, by simp⟩
  · intro K hK hinv
    exact hirr K hK (fun g v hv => hinv _ ⟨g, rfl⟩ v hv)
