import OMAStatements.S_arxiv_1912_12365

open Matrix
open scoped ComplexOrder
open OMA.S_arxiv_1912_12365

private def step : F := FreeGroup.of (0 : Fin 2) ^ 2

private lemma step_norm_pow (n : ℕ) : (step ^ n).norm = 2 * n := by
  rw [step, ← pow_mul, FreeGroup.norm_of_pow]

private lemma step_ne_one : step ≠ 1 := by
  intro h
  have hn := step_norm_pow 1
  simp [h] at hn

private def Near (g h : F) : Prop := g⁻¹ * h = step ∨ g⁻¹ * h = step⁻¹

private lemma near_symm {g h : F} (hgh : Near g h) : Near h g := by
  rcases hgh with he | he
  · right
    simpa using congrArg Inv.inv he
  · left
    simpa using congrArg Inv.inv he

private lemma near_unique {s : Finset F} (hs : Admissible 2 s)
    {g h k : F} (hh : h ∈ s) (hk : k ∈ s) (he : Near g h) (hf : Near g k) : h = k := by
  have decode {x z : F} (e : g⁻¹ * x = z) : x = g * z := by
    calc
      x = g * (g⁻¹ * x) := by simp
      _ = g * z := by rw [e]
  rcases he with he | he <;> rcases hf with hf | hf
  · rw [decode he, decode hf]
  · have hc := hs k hk h hh
    rw [decode he, decode hf] at hc
    have q : (g * step⁻¹)⁻¹ * (g * step) = step ^ 2 := by rw [pow_two]; group
    rw [q, step_norm_pow] at hc
    omega
  · have hc := hs h hh k hk
    rw [decode he, decode hf] at hc
    have q : (g * step⁻¹)⁻¹ * (g * step) = step ^ 2 := by rw [pow_two]; group
    rw [q, step_norm_pow] at hc
    omega
  · rw [decode he, decode hf]

private def baseKernel : Kernel 1 := fun g _ _ => if g = 1 then 1 else 0

private noncomputable def pairKernel : Kernel 1 := fun g _ _ =>
  (if g = 1 then 1 else 0) + if g = step ∨ g = step⁻¹ then (1 / 2 : ℂ) else 0

private instance : DecidableRel Near := fun g h => inferInstanceAs
  (Decidable (g⁻¹ * h = step ∨ g⁻¹ * h = step⁻¹))

private def adj (s : Finset F) : Matrix (s × Fin 1) (s × Fin 1) ℂ :=
  fun i j => if Near i.1.val j.1.val then 1 else 0

private lemma gram_base (s : Finset F) : kernelGram baseKernel s = 1 := by
  ext i j
  have hij : i.1.val = j.1.val ↔ i = j := by
    constructor
    · intro h
      exact Prod.ext (Subtype.ext h) (Subsingleton.elim _ _)
    · rintro rfl
      rfl
  simp [kernelGram, baseKernel, Matrix.one_apply, inv_mul_eq_one, hij]

private lemma gram_pair (s : Finset F) : kernelGram pairKernel s = 1 + (1 / 2 : ℂ) • adj s := by
  rw [← gram_base s]
  ext i j
  simp only [kernelGram, pairKernel, baseKernel, adj, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Near]
  by_cases h : (i.1.val⁻¹ * j.1.val = step ∨ i.1.val⁻¹ * j.1.val = step⁻¹) <;> simp [h]

private lemma row_bound {ι : Type*} [Fintype ι] {A : ι → ι → Prop} [DecidableRel A]
    (hA : ∀ i j k, A i j → A i k → j = k) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (i : ι) :
    (∑ j, if A i j then v i else 0) ≤ v i := by
  classical
  by_cases h : ∃ j, A i j
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hk
      have hn : ¬ A i k := fun he => hk (hA i k j he hj)
      simp [hn]
    · simp
  · simp only [not_exists] at h
    simpa [h] using hv i

private lemma match_psd (s : Finset F) (hs : Admissible 2 s)
    (t : ℝ) (ht : |t| ≤ 1) : (1 + (t : ℂ) • adj s).PosSemidef := by
  classical
  have hH : (1 + (t : ℂ) • adj s).IsHermitian := by
    refine isHermitian_one.add ?_
    apply IsHermitian.ext
    intro i j
    change star ((t : ℂ) * adj s j i) = (t : ℂ) * adj s i j
    have hsym : Near j.1.val i.1.val ↔ Near i.1.val j.1.val := ⟨near_symm, near_symm⟩
    unfold adj
    rw [if_congr hsym rfl rfl]
    split <;> simp
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  apply RCLike.nonneg_iff.mpr
  refine ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩
  let A (i j : s × Fin 1) : Prop := Near i.1.val j.1.val
  have hu (i j k : s × Fin 1) (hj : A i j) (hk : A i k) : j = k :=
    Prod.ext (Subtype.ext (near_unique hs j.1.property k.1.property hj hk))
      (Subsingleton.elim _ _)
  let u (i : s × Fin 1) : ℝ := Complex.normSq (x i)
  have huo (i) : 0 ≤ u i := Complex.normSq_nonneg _
  have lower (i j : s × Fin 1) :
      -(u i + u j) / 2 ≤ t * (star (x i) * x j).re := by
    have h₁ : 0 ≤ Complex.normSq (x i + x j) := Complex.normSq_nonneg _
    have h₂ : 0 ≤ Complex.normSq (x i - x j) := Complex.normSq_nonneg _
    have hr₁ : -(u i + u j) / 2 ≤ (star (x i) * x j).re := by
      dsimp [u]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im] at h₁ ⊢
      nlinarith
    have hr₂ : (star (x i) * x j).re ≤ (u i + u j) / 2 := by
      dsimp [u]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im] at h₂ ⊢
      nlinarith
    have hrt : |(star (x i) * x j).re| ≤ (u i + u j) / 2 := abs_le.mpr ⟨by linarith, hr₂⟩
    have hm := mul_le_mul ht hrt (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    rw [← abs_mul, one_mul] at hm
    linarith [(abs_le.mp hm).1]
  have hU (i : s × Fin 1) : (∑ j, if A i j then u i else 0) ≤ u i :=
    row_bound hu u huo i
  have hV (j : s × Fin 1) : (∑ i, if A i j then u j else 0) ≤ u j := by
    have hi : ∀ i, A i j ↔ A j i := fun i => ⟨near_symm, near_symm⟩
    simp_rw [hi]
    exact hU j
  have hsum : (∑ i, ∑ j, if A i j then (u i + u j) / 2 else 0) ≤ ∑ i, u i := by
    have h₁ : (∑ i, ∑ j, if A i j then u i else 0) ≤ ∑ i, u i :=
      Finset.sum_le_sum fun i _ => hU i
    have h₂ : (∑ i, ∑ j, if A i j then u j else 0) ≤ ∑ j, u j := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => hV i
    have he (i j : s × Fin 1) :
        (if A i j then (u i + u j) / 2 else 0) =
          ((if A i j then u i else 0) + (if A i j then u j else 0)) / 2 := by
      split <;> simp_all
    simp_rw [he, ← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  have hbound :
      -(∑ i, u i) ≤ ∑ i, ∑ j, if A i j then t * (star (x i) * x j).re else 0 := by
    calc
      -(∑ i, u i) ≤ -(∑ i, ∑ j, if A i j then (u i + u j) / 2 else 0) := by linarith
      _ ≤ _ := by
        simp only [← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases hij : A i j
        · rw [if_pos hij, if_pos hij]
          simpa only [neg_div] using lower i j
        · simp [hij]
  have he (i j : s × Fin 1) :
      (star (x i) * ((t : ℂ) • adj s) i j * x j).re =
        if A i j then t * (star (x i) * x j).re else 0 := by
    rw [Matrix.smul_apply, smul_eq_mul]
    change (star (x i) * ((t : ℂ) * (if A i j then 1 else 0)) * x j).re = _
    split
    · rw [mul_one, mul_comm (star (x i)) (t : ℂ), mul_assoc, Complex.re_ofReal_mul]
    · simp
  change 0 ≤ (star x ⬝ᵥ ((1 + (t : ℂ) • adj s) *ᵥ x)).re
  simp only [add_mulVec, one_mulVec, dotProduct_add, Complex.add_re]
  have hdiag : (star x ⬝ᵥ x).re = ∑ i, u i := by
    rw [dotProduct, Complex.re_sum]
    simp [u, Complex.mul_re, Complex.normSq_apply]
  rw [hdiag]
  have hoff : (star x ⬝ᵥ (((t : ℂ) • adj s) *ᵥ x)).re =
      ∑ i, ∑ j, if A i j then t * (star (x i) * x j).re else 0 := by
    simp only [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum, Pi.star_apply]
    simp_rw [← mul_assoc, he]
  rw [hoff]
  linarith

private lemma local_base : LocalStrict 2 baseKernel := by
  refine ⟨?_, fun s _ => ?_⟩
  · ext i j
    simp [baseKernel, Matrix.one_apply, Subsingleton.elim i j]
  · rw [gram_base]
    exact PosDef.one

private lemma local_pair : LocalStrict 2 pairKernel := by
  refine ⟨?_, fun s hs => ?_⟩
  · ext i j
    simp [pairKernel, Matrix.one_apply, Subsingleton.elim i j, step_ne_one,
      Ne.symm step_ne_one]
  · rw [gram_pair]
    have h := match_psd s hs 1 (by norm_num)
    have hp := (PosDef.one : (1 : Matrix (s × Fin 1) (s × Fin 1) ℂ).PosDef).smul
      (a := (1 / 2 : ℝ)) (by norm_num)
    have hq := PosDef.posSemidef_add (h.smul (a := (1 / 2 : ℝ)) (by norm_num)) hp
    convert hq using 1
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    ring

private lemma local_upper (s : Finset F) (hs : Admissible 2 s) :
    DominatedOn baseKernel pairKernel (3 / 2) s := by
  unfold DominatedOn
  rw [gram_base, gram_pair]
  have h := (match_psd s hs (-1) (by norm_num)).smul (a := (1 / 2 : ℝ)) (by norm_num)
  convert h using 1
  ext i j
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
  ring

private lemma local_lower (s : Finset F) (hs : Admissible 2 s) :
    DominatedOn pairKernel baseKernel 2 s := by
  unfold DominatedOn
  rw [gram_base, gram_pair]
  convert match_psd s hs 1 (by norm_num) using 1
  ext i j
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  ring

private def triple (C : Kernel 1) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => C ((step ^ i.val)⁻¹ * step ^ j.val) 0 0

private lemma triple_strict (C : Kernel 1) (hC : GlobalStrict C) : (triple C).PosDef := by
  let f (i : Fin 3) := step ^ i.val
  let s := Finset.univ.image f
  let e (i : Fin 3) : s × Fin 1 := (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩, 0)
  refine (hC s).submatrix (e := e) ?_
  intro i j h
  have he : f i = f j := congrArg (fun z : s × Fin 1 => z.1.val) h
  apply Fin.ext
  have hn : 2 * i.val = 2 * j.val := by
    simpa [f, step_norm_pow] using congrArg FreeGroup.norm he
  omega

private lemma triple_dom (C D : Kernel 1) (t : ℝ) (h : ∀ s, DominatedOn C D t s) :
    ((t : ℂ) • triple C - triple D).PosSemidef := by
  let f (i : Fin 3) := step ^ i.val
  let s := Finset.univ.image f
  let e (i : Fin 3) : s × Fin 1 := (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩, 0)
  exact (h s).submatrix e

private lemma step_values {C: Kernel 1} {K : Kernel 1}
    (h : ∀ g : F, g.norm ≤ 2 → C g = K g) :
    C 1 0 0 = K 1 0 0 ∧ C step 0 0 = K step 0 0 ∧ C step⁻¹ 0 0 = K step⁻¹ 0 0 := by
  have hn : step.norm = 2 := by simpa using step_norm_pow 1
  exact ⟨congrFun (congrFun (h 1 (by simp)) 0) 0,
    congrFun (congrFun (h step (by simp [hn])) 0) 0,
    congrFun (congrFun (h step⁻¹ (by simp [hn])) 0) 0⟩

private lemma triple_obstruction (C D : Kernel 1)
    (hC : ∀ g : F, g.norm ≤ 2 → C g = pairKernel g)
    (hD : ∀ g : F, g.norm ≤ 2 → D g = baseKernel g)
    (hDpos : GlobalStrict D)
    (hX : ((3 / 2 : ℂ) • triple D - triple C).PosSemidef)
    (hY : ((2 : ℂ) • triple C - triple D).PosSemidef) : False := by
  have hpC := step_values hC
  have hpD := step_values hD
  simp [pairKernel, step_ne_one, Ne.symm step_ne_one] at hpC
  simp [baseKernel, step_ne_one] at hpD
  let X : Matrix (Fin 3) (Fin 3) ℂ := (3 / 2 : ℂ) • triple D - triple C
  let Y : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • triple C - triple D
  let u : Fin 3 → ℂ := ![1, 1, 0]
  let v : Fin 3 → ℂ := ![1, -1, 0]
  have hXu : X *ᵥ u = 0 := (hX.dotProduct_mulVec_zero_iff u).mp (by
    simp [u, dotProduct, mulVec, Fin.sum_univ_three, triple, hpC, hpD,
      Matrix.sub_apply, Matrix.smul_apply, pow_zero, pow_one]
    norm_num)
  have hYv : Y *ᵥ v = 0 := (hY.dotProduct_mulVec_zero_iff v).mp (by
    simp [v, dotProduct, mulVec, Fin.sum_univ_three, triple, hpC, hpD,
      Matrix.sub_apply, Matrix.smul_apply, pow_zero, pow_one]
    norm_num)
  have hrel : (step ^ 2)⁻¹ * step = step⁻¹ := by
    rw [pow_two]
    group
  have hXu2 := congrFun hXu (2 : Fin 3)
  have hYv2 := congrFun hYv (2 : Fin 3)
  simp [X, u, mulVec, dotProduct, Fin.sum_univ_three, triple, hrel, hpC, hpD,
    Matrix.sub_apply, Matrix.smul_apply, pow_zero, pow_one] at hXu2
  simp [Y, v, mulVec, dotProduct, Fin.sum_univ_three, triple, hrel, hpC, hpD,
    Matrix.sub_apply, Matrix.smul_apply, pow_zero, pow_one] at hYv2
  have hDD : triple D 2 0 = 1 := by
    change D (step ^ 2)⁻¹ 0 0 = 1
    linear_combination hXu2 + hYv2 / 2
  have hDP := triple_strict D hDpos
  have hDC : triple D 0 2 = 1 := by
    simpa [hDD] using (hDP.isHermitian.apply 0 2).symm
  let w : Fin 3 → ℂ := ![1, 0, -1]
  have hw : w ≠ 0 := by
    intro hn
    have hw0 := congrFun hn (0 : Fin 3)
    norm_num [w] at hw0
  have hdiag (i : Fin 3) : triple D i i = 1 := by
    simp [triple, hpD]
  have hwpos := hDP.dotProduct_mulVec_pos hw
  have hw2 : (![1, 0, -1] : Fin 3 → ℂ) 2 = -1 := rfl
  norm_num [w, dotProduct, mulVec, Fin.sum_univ_three, hdiag, hDD, hDC, hw2] at hwpos

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_12365.main) := by
  intro h
  let initial : Fin 2 → Kernel 1 := ![baseKernel, pairKernel]
  have hl (i : Fin 2) : LocalStrict 2 (initial i) := by
    fin_cases i
    · exact local_base
    · exact local_pair
  obtain ⟨extension, hExt, hEnergy⟩ := h 2 1 2 1 (by norm_num) initial hl
  have hUpper := triple_dom (extension 0) (extension 1) (3 / 2)
    ((hEnergy 0 1 (3 / 2)).mp local_upper)
  have hLower := triple_dom (extension 1) (extension 0) 2
    ((hEnergy 1 0 2).mp local_lower)
  exact triple_obstruction (extension 1) (extension 0)
    (hExt 1).2 (hExt 0).2 (hExt 0).1 (by simpa using hUpper) (by simpa using hLower)
