import OMAStatements.S_mo_74046

namespace OMA.Mo74046

section NumberTheory
open Polynomial NumberField mixedEmbedding MeasureTheory
open scoped Classical NNReal ENNReal

lemma fieldOfDegree (m : ℕ) : ∃ (K : Type) (_ : Field K),
    ∃ (_ : NumberField K), Module.finrank ℚ K = m + 1 ∧ ∃ w : InfinitePlace K, w.IsReal := by
  let p : Polynomial ℤ := X ^ (m + 1) - C 2
  have hp : p.Monic := monic_X_pow_sub_C _ (Nat.succ_ne_zero m)
  have hd : p.degree = (m + 1 : ℕ) := degree_X_pow_sub_C (Nat.succ_pos m) _
  let I : Ideal ℤ := Ideal.span {2}
  have hi : I.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).2 (by norm_num)
  have hpi : Irreducible p := by
    apply irreducible_of_eisenstein_criterion hi
    · rw [hp, show I = Ideal.span {2} from rfl, Ideal.mem_span_singleton]
      norm_num
    · intro j hj
      have hj' : j ≠ m + 1 := by intro h; subst j; simp [hd] at hj
      change (X ^ (m + 1) - C (2 : ℤ)).coeff j ∈ I
      rw [coeff_sub, coeff_X_pow, if_neg hj', coeff_C]
      split <;> norm_num [I, Ideal.mem_span_singleton]
    · rw [hd]; exact_mod_cast Nat.succ_pos m
    · change (X ^ (m + 1) - C (2 : ℤ)).coeff 0 ∉ I ^ 2
      rw [coeff_sub, coeff_X_pow, if_neg (Nat.succ_ne_zero m).symm, coeff_C_zero,
        show I = Ideal.span {2} from rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num
    · exact hp.isPrimitive
  let q : Polynomial ℚ := X ^ (m + 1) - 2
  have hq : Irreducible q := by
    simpa [p, q] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive).mp hpi
  let : Fact (Irreducible q) := ⟨hq⟩
  let K := AdjoinRoot q
  let f : K →+* ℝ := AdjoinRoot.lift (Rat.castHom ℝ) ((2 : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ))) (by
    simp only [q, eval₂_sub, eval₂_pow, eval₂_X, eval₂_ofNat, sub_eq_zero]
    simpa only [one_div] using Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 2) (Nat.succ_ne_zero m))
  let g := Complex.ofRealHom.comp f
  refine ⟨K, inferInstance, inferInstance, ?_, InfinitePlace.mk g, ⟨g, ?_, rfl⟩⟩
  · change Module.finrank ℚ (Polynomial ℚ ⧸ Ideal.span {q}) = _
    rw [finrank_quotient_span_eq_natDegree]
    exact natDegree_X_pow_sub_C (R := ℚ) (n := m+1) (r := 2)
  · rw [ComplexEmbedding.isReal_iff]
    apply RingHom.ext
    intro x
    change star ((f x : ℝ) : ℂ) = ((f x : ℝ) : ℂ)
    simp

lemma smallElement (K : Type) [Field K] [NumberField K] (m : ℕ)
    (hm : Module.finrank ℚ K = m + 1) (w : InfinitePlace K) (hw : w.IsReal) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∃ a : RingOfIntegers K, a ≠ 0 ∧
      w (a : K) ≤ C * r ^ m ∧ ∀ v : InfinitePlace K, v ≠ w → v (a : K) ≤ 1 / r := by
  have hv := minkowskiBound_lt_top K (1 : (FractionalIdeal (nonZeroDivisors (RingOfIntegers K)) K)ˣ)
  obtain ⟨C, hC, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hv
  let D : ℝ≥0 := max 1 C
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D, by exact_mod_cast hD, ?_⟩
  intro r hr
  let R : ℝ≥0 := ⟨r, by linarith⟩
  have hR : R ≠ 0 := by intro h; have := congrArg NNReal.toReal h; change r = 0 at this; linarith
  obtain ⟨g, hg, hp⟩ := adjust_f K (w₁ := w) (f := fun _ => R⁻¹) D (fun _ _ => inv_ne_zero hR)
  have hw1 : w.mult = 1 := hw.mult_eq_one
  have hs : ∑ v ∈ Finset.univ.erase w, (v : InfinitePlace K).mult = m := by
    have he := Finset.sum_erase_add (s := Finset.univ) (fun v : InfinitePlace K => v.mult) (Finset.mem_univ w)
    rw [InfinitePlace.sum_mult_eq, hm, hw1] at he
    omega
  have hp' : g w * (R ^ m)⁻¹ = D := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at hp
    rw [hw1, pow_one] at hp
    rw [← hp]
    congr 1
    rw [Finset.prod_congr rfl (fun v hv => congrArg (fun x => x ^ v.mult) (hg v (Finset.ne_of_mem_erase hv))), Finset.prod_pow_eq_pow_sum, hs, inv_pow]
  have hg' : g w = D * R ^ m := (div_eq_iff (pow_ne_zero _ hR)).mp (by simpa [div_eq_mul_inv] using hp')
  obtain ⟨a, ha, h⟩ := exists_ne_zero_mem_ringOfIntegers_lt K (f := g) (by
    rw [convexBodyLT_volume, hp]
    exact hC.trans_le (by
      calc (↑C : ℝ≥0∞) ≤ ↑D := by exact_mod_cast le_max_right (1 : ℝ≥0) C
           _ = 1 * (↑D : ℝ≥0∞) := (one_mul _).symm
           _ ≤ _ := by
             gcongr
             exact_mod_cast one_le_convexBodyLTFactor K))
  refine ⟨a, ha, ?_, ?_⟩
  · have hh := (h w).le
    rw [hg', NNReal.coe_mul, NNReal.coe_pow] at hh
    exact hh
  · intro v hv
    have hh := (h v).le
    rw [hg v hv, NNReal.coe_inv] at hh
    change v (a : K) ≤ r⁻¹ at hh
    simpa only [one_div] using hh

lemma rounding (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : mixedSpace K,
      ∃ a : RingOfIntegers K, ‖y - mixedEmbedding K (a : K)‖ ≤ D := by
  let b := mixedEmbedding.latticeBasis K
  let c := RingOfIntegers.basis K
  refine ⟨∑ i, ‖b i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro y
  let z := fun i => ⌊b.equivFun y i⌋
  refine ⟨∑ i, z i • c i, ?_⟩
  have h : mixedEmbedding K (((∑ i, z i • c i : RingOfIntegers K)) : K) = ∑ i, (z i : ℝ) • b i := by
    simp only [map_sum, map_zsmul, b, c, latticeBasis_apply, integralBasis_apply, Int.cast_smul_eq_zsmul]
  rw [h]
  have he : y = ∑ i, b.equivFun y i • b i := (b.sum_equivFun y).symm
  nth_rewrite 1 [he]
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← sub_smul, _root_.norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  apply mul_le_of_le_one_left (norm_nonneg _)
  change Int.fract (b.equivFun y i) ≤ 1
  exact (Int.fract_lt_one _).le

lemma mixedApprox (K : Type) [Field K] [NumberField K] (m : ℕ)
    (w : InfinitePlace K) (hw : w.IsReal) (C D : ℝ) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (small : ∀ r : ℝ, 1 ≤ r → ∃ a : RingOfIntegers K, a ≠ 0 ∧
      w (a : K) ≤ C * r ^ m ∧ ∀ v : InfinitePlace K, v ≠ w → v (a : K) ≤ 1 / r)
    (round : ∀ y : mixedSpace K, ∃ a : RingOfIntegers K,
      ‖y - mixedEmbedding K (a : K)‖ ≤ D) :
    ∀ (r : ℝ), 1 ≤ r → ∀ y : mixedSpace K,
      ∃ (b : RingOfIntegers K) (s : ℝ), ‖y - mixedEmbedding K (b : K)‖ ≤ D * C * r ^ m ∧
      ‖y - mixedEmbedding K (b : K) - s • ((Pi.single ⟨w, hw⟩ 1, 0) : mixedSpace K)‖ ≤ D / r := by
  intro r hr y
  obtain ⟨a, ha, haw, hav⟩ := small r hr
  let A := mixedEmbedding K (a : K)
  let J := mixedEmbedding K ((a : K)⁻¹)
  have hAJ : A * J = 1 := by
    dsimp [A, J]; rw [← map_mul, mul_inv_cancel₀ (by exact_mod_cast ha), map_one]
  obtain ⟨b, hb⟩ := round (J * y)
  let u := y - mixedEmbedding K ((a * b : RingOfIntegers K) : K)
  have hu : u = A * (J * y - mixedEmbedding K (b : K)) := by
    simp only [u, mul_sub, ← mul_assoc, hAJ, one_mul, A, ← map_mul]
  have hU (v : InfinitePlace K) : normAtPlace v u ≤ v (a : K) * D := by
    rw [hu, map_mul, show normAtPlace v A = v (a : K) from normAtPlace_apply v _]
    apply mul_le_mul_of_nonneg_left _ (apply_nonneg v _)
    have pp := Finset.le_sup' (f := fun v => normAtPlace v (J * y - mixedEmbedding K (b : K))) (Finset.mem_univ v)
    rw [← norm_eq_sup'_normAtPlace] at pp
    exact pp.trans hb
  have hU' (v : InfinitePlace K) (hv : v ≠ w) : normAtPlace v u ≤ D / r := by
    calc _ ≤ v (a : K) * D := hU v
         _ ≤ (1 / r) * D := mul_le_mul_of_nonneg_right (hav v hv) hD
         _ = D / r := by ring
  let s := u.1 ⟨w, hw⟩
  let f : {v : InfinitePlace K // v.IsReal} → ℝ := Pi.single ⟨w, hw⟩ 1
  refine ⟨a*b, s, ?_, ?_⟩
  · change ‖u‖ ≤ _
    rw [norm_eq_sup'_normAtPlace, Finset.sup'_le_iff]
    intro v _
    by_cases hv : v = w
    · subst v
      calc _ ≤ w (a : K) * D := hU w
           _ ≤ (C * r ^ m) * D := mul_le_mul_of_nonneg_right haw hD
           _ = _ := by ring
    · have hp : 1 ≤ r ^ m := one_le_pow₀ hr
      have hq : D / r ≤ D := div_le_self hD hr
      exact (hU' v hv).trans (hq.trans (by nlinarith [mul_nonneg hD (sub_nonneg.mpr hC), mul_nonneg (show 0 ≤ D * C by positivity) (sub_nonneg.mpr hp)]))
  · change ‖u - s • ((f, 0) : mixedSpace K)‖ ≤ _
    rw [norm_eq_sup'_normAtPlace, Finset.sup'_le_iff]
    intro v _
    by_cases hv : v = w
    · subst v
      rw [normAtPlace_apply_of_isReal hw]
      change ‖s - s * f ⟨w, hw⟩‖ ≤ _
      simpa [f] using (div_nonneg hD (show 0 ≤ r by linarith))
    · rcases v.isReal_or_isComplex with hvr | hvc
      · have hh : (⟨v, hvr⟩ : { w : InfinitePlace K // w.IsReal }) ≠ ⟨w, hw⟩ := fun h => hv (congrArg Subtype.val h)
        rw [normAtPlace_apply_of_isReal hvr]
        change ‖u.1 ⟨v, hvr⟩ - s * f ⟨v, hvr⟩‖ ≤ _
        simpa [f, Pi.single_eq_of_ne hh, normAtPlace_apply_of_isReal hvr] using hU' v hv
      · simpa [normAtPlace_apply_of_isComplex hvc] using hU' v hv

lemma netFromMixed (K : Type) [Field K] [NumberField K] (m : ℕ)
    (hm : Module.finrank ℚ K = m + 1) (e : mixedSpace K) (he : e ≠ 0) (E F : ℝ)
    (hF : 0 ≤ F)
    (ap : ∀ (r : ℝ), 1 ≤ r → ∀ y : mixedSpace K,
      ∃ (b : RingOfIntegers K) (s : ℝ), ‖y - mixedEmbedding K (b : K)‖ ≤ E * r ^ m ∧
      ‖y - mixedEmbedding K (b : K) - s • e‖ ≤ F / r) :
    ∃ (a : Fin m → ℝ) (C : ℝ), 1 ≤ C ∧ ∀ (r : ℝ), 1 ≤ r →
      ∀ (t : ℝ) (x : Fin m → ℝ), ∃ (n : ℤ) (z : Fin m → ℤ),
        |(n : ℝ) - t| ≤ C * r ^ m ∧
        ∀ i, |(n : ℝ) * a i - x i - z i| ≤ C / r := by
  let b := latticeBasis K
  let c := RingOfIntegers.basis K
  let j : Module.Free.ChooseBasisIndex ℤ (RingOfIntegers K) ≃ Fin (m+1) :=
    Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_basis (integralBasis K), hm, Fintype.card_fin])
  let L := ((b.reindex j).equivFun).toContinuousLinearEquiv
  have hL (x : mixedSpace K) (i : Fin (m+1)) : |L x i| ≤ ‖L.toContinuousLinearMap‖ * ‖x‖ :=
    (norm_le_pi_norm (L x) i).trans (L.toContinuousLinearMap.le_opNorm x)
  obtain ⟨k, hk⟩ : ∃ k, L e k ≠ 0 := by
    by_contra! h
    apply he
    exact L.injective (by ext i; simp [h])
  let a : Fin m → ℝ := fun i => L e (k.succAbove i) / L e k
  have ha (i : Fin m) : L e k * a i = L e (k.succAbove i) := by dsimp [a]; field_simp
  let M : ℝ := 1 + ∑ i, |a i|
  have hM (i : Fin m) : |a i| ≤ M := by
    have hh := Finset.single_le_sum (f := fun i => |a i|) (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    dsimp [M]; linarith
  let Q := ‖L.toContinuousLinearMap‖
  let C := max 1 (max (Q * E) ((1+M) * Q * F))
  refine ⟨a, C, le_max_left _ _, ?_⟩
  intro r hr t x
  let u : Fin (m+1) → ℝ := k.insertNth t (fun i => t * a i - x i)
  obtain ⟨p, s, h₁, h₂⟩ := ap r hr (L.symm u)
  let z := fun i : Fin (m+1) => c.repr p (j.symm i)
  have hz (i : Fin (m+1)) : L (mixedEmbedding K (p : K)) i = (z i : ℝ) := by
    change (b.reindex j).equivFun (mixedEmbedding K (p : K)) i = _
    rw [Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply, latticeBasis_repr_apply]
    simp [z, c]
  refine ⟨z k, fun i => z (k.succAbove i), ?_, ?_⟩
  · have h := hL (L.symm u - mixedEmbedding K (p : K)) k
    simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply, Pi.sub_apply, hz] at h
    rw [show u k = t by simp [u], abs_sub_comm] at h
    refine h.trans ((mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _)) (by positivity)
  · intro i
    let v := L (L.symm u - mixedEmbedding K (p : K) - s • e)
    have hv (j : Fin (m+1)) : |v j| ≤ Q * (F / r) :=
      (hL _ _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    have hv₀ : v k = t - (z k : ℝ) - s * L e k := by simp [v, u, hz]
    have hv₁ : v (k.succAbove i) = t * a i - x i - (z (k.succAbove i) : ℝ) - s * L e (k.succAbove i) := by
      simp [v, u, hz]
    rw [show (z k : ℝ) * a i - x i - (z (k.succAbove i) : ℝ) = v (k.succAbove i) - v k * a i by
      rw [hv₀, hv₁, ← ha i]; ring]
    calc _ ≤ |v (k.succAbove i)| + |v k * a i| := abs_sub _ _
         _ ≤ Q * (F / r) + (Q * (F / r)) * M := by
           rw [abs_mul]
           exact add_le_add (hv _) (mul_le_mul (hv _) (hM i) (abs_nonneg _) (by positivity))
         _ = ((1 + M) * Q * F) / r := by ring
         _ ≤ _ := div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right 1 _)) (by linarith)

lemma torusNet (m : ℕ) :
    ∃ (a : Fin m → ℝ) (C : ℝ), 1 ≤ C ∧ ∀ (r : ℝ), 1 ≤ r →
      ∀ (t : ℝ) (x : Fin m → ℝ), ∃ (n : ℤ) (z : Fin m → ℤ),
        |(n : ℝ) - t| ≤ C * r ^ m ∧
        ∀ i, |(n : ℝ) * a i - x i - z i| ≤ C / r := by
  obtain ⟨K, _, _, hm, w, hw⟩ := fieldOfDegree m
  obtain ⟨C, hC, small⟩ := smallElement K m hm w hw
  obtain ⟨D, hD, round⟩ := rounding K
  let e : mixedSpace K := (Pi.single ⟨w, hw⟩ 1, 0)
  have he : e ≠ 0 := by
    intro h
    have hh := congrArg (fun p : mixedSpace K => p.1 ⟨w, hw⟩) h
    simp [e] at hh
  exact netFromMixed K m hm e he (D*C) D hD (mixedApprox K m w hw C D hC hD small round)

end NumberTheory

open Matrix
open scoped NNReal

noncomputable def rot {m : ℕ} (j : Fin m) (t : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.of (fun i => if i = 0 then Real.cos t • Pi.single 0 1 - Real.sin t • Pi.single j.succ 1
    else if i = j.succ then Real.sin t • Pi.single 0 1 + Real.cos t • Pi.single j.succ 1
    else Pi.single i 1)

lemma rot_act {m : ℕ} (j : Fin m) (t : ℝ) (v : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    (rot j t).mulVec v i = if i = 0 then Real.cos t * v 0 - Real.sin t * v j.succ
      else if i = j.succ then Real.sin t * v 0 + Real.cos t * v j.succ else v i := by
  unfold rot
  change (if i = 0 then Real.cos t • Pi.single 0 1 - Real.sin t • Pi.single j.succ 1
    else if i = j.succ then Real.sin t • Pi.single 0 1 + Real.cos t • Pi.single j.succ 1
    else Pi.single i 1) ⬝ᵥ v = _
  split
  · simp [sub_dotProduct, smul_dotProduct]
  · split <;> simp [add_dotProduct, smul_dotProduct]

lemma rot_zero {m : ℕ} (j : Fin m) : rot j 0 = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  ext i
  rw [rot_act, one_mulVec]
  split_ifs <;> simp_all

lemma rot_add {m : ℕ} (j : Fin m) (t s : ℝ) : rot j (t+s) = rot j t * rot j s := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  ext i
  rw [← Matrix.mulVec_mulVec]
  simp only [rot_act, Fin.succ_ne_zero, if_false, if_true, Real.cos_add, Real.sin_add]
  split_ifs <;> ring

lemma rot_trans {m : ℕ} (j : Fin m) (t : ℝ) : (rot j t).transpose = rot j (-t) := by
  ext i k
  simp only [rot, Matrix.transpose_apply, Matrix.of_apply, Real.cos_neg, Real.sin_neg]
  have h := j.succ_ne_zero
  by_cases hi : i = 0 <;> by_cases hk : k = 0 <;>
    by_cases hi' : i = j.succ <;> by_cases hk' : k = j.succ <;>
    simp_all [Pi.single_apply, eq_comm]

lemma rot_pow {m : ℕ} (j : Fin m) (t : ℝ) (n : ℕ) : rot j t ^ n = rot j ((n : ℝ)*t) := by
  induction n with
  | zero => simp [rot_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, rot_add]

noncomputable def dir {m : ℕ} (l : List (Fin m)) (t : Fin m → ℝ) : Fin (m+1) → ℝ :=
  ((l.map fun j => rot j (2 * Real.pi * t j)).prod).mulVec (Pi.single 0 1)

lemma dir_cons {m : ℕ} (j : Fin m) (l : List (Fin m)) (t : Fin m → ℝ) :
    dir (j::l) t = (rot j (2*Real.pi*t j)).mulVec (dir l t) := by
  simp only [dir, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]

lemma dir_congr {m : ℕ} (l : List (Fin m)) (t u : Fin m → ℝ) (h : ∀ j ∈ l, t j = u j) :
    dir l t = dir l u := by
  unfold dir
  rw [List.map_congr_left (fun j hj => by rw [h j hj])]

lemma dir_smooth {m : ℕ} (l : List (Fin m)) : ContDiff ℝ 1 (dir l) := by
  induction l with
  | nil =>
    have h : dir ([] : List (Fin m)) = fun _ => Pi.single 0 1 := by
      funext t
      simp only [dir, List.map_nil, List.prod_nil, one_mulVec]
    rw [h]; exact contDiff_const
  | cons j l ih =>
    rw [contDiff_pi] at ih ⊢
    intro i
    simp only [dir_cons, rot_act]
    split_ifs <;> fun_prop

lemma dir_period {m : ℕ} (l : List (Fin m)) (t : Fin m → ℝ) (z : Fin m → ℤ) :
    dir l (fun i => t i + z i) = dir l t := by
  induction l with
  | nil => simp [dir]
  | cons j l ih =>
    rw [dir_cons, dir_cons, ih]
    ext i
    simp only [rot_act]
    rw [show 2 * Real.pi * (t j + (z j : ℝ)) = 2 * Real.pi * t j + z j * (2 * Real.pi) by ring]
    simp

lemma dir_surj {m : ℕ} (l : List (Fin m)) (hn : l.Nodup) (v : Fin (m+1) → ℝ)
    (h₀ : 0 ≤ v 0) (hv : ∑ i, v i ^ 2 = 1) (hs : ∀ j, j ∉ l → v j.succ = 0) :
    ∃ t : Fin m → ℝ, dir l t = v := by
  induction l generalizing v with
  | nil =>
    refine ⟨0, ?_⟩
    have hz (j : Fin m) : v j.succ = 0 := hs j (by simp)
    simp [Fin.sum_univ_succ, hz] at hv
    have h1 : v 0 = 1 := hv.resolve_right (by linarith)
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [dir, h1]
    · simp [dir, hz]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    let z : ℂ := ⟨v 0, v j.succ⟩
    let u := Function.update (Function.update v j.succ 0) 0 ‖z‖
    have hu₀ : u 0 = ‖z‖ := Function.update_self _ _ _
    have huj : u j.succ = 0 := by simp [u, Fin.succ_ne_zero]
    have hrest (i : Fin m) (hi : i ≠ j) : u i.succ = v i.succ := by simp [u, hi, Fin.succ_ne_zero]
    have hu : ∑ i, u i ^ 2 = 1 := by
      rw [Fin.sum_univ_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hu₀, huj, Complex.sq_norm]
      rw [Fin.sum_univ_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hv
      have hsum : ∑ i ∈ Finset.univ.erase j, u i.succ ^ 2 = ∑ i ∈ Finset.univ.erase j, v i.succ ^ 2 :=
        Finset.sum_congr rfl (fun i hi => by rw [hrest i (Finset.ne_of_mem_erase hi)])
      rw [hsum]
      change (v 0 * v 0 + v j.succ * v j.succ) + _ = _
      linarith
    obtain ⟨t, ht⟩ := ih hl u (hu₀ ▸ norm_nonneg z) hu (by
      intro i hi
      by_cases h : i = j
      · subst i; exact huj
      · exact (hrest i h).trans (hs i (by simp [h, hi])))
    let s := Function.update t j (z.arg / (2 * Real.pi))
    have hst : dir l s = dir l t := dir_congr _ _ _ (fun i hi => by
      change Function.update t j _ i = t i
      rw [Function.update_of_ne (show i ≠ j from fun h => hj (h ▸ hi))])
    refine ⟨s, ?_⟩
    rw [dir_cons, hst, ht, show 2 * Real.pi * s j = z.arg by dsimp [s]; simp; field_simp [Real.pi_ne_zero]]
    ext i
    rw [rot_act]
    split_ifs with hi hi'
    · subst i
      simp [hu₀, huj, mul_comm, z]
    · subst i
      simp [hu₀, huj, mul_comm, z]
    · simp [u, hi, hi']

noncomputable def ang (m : ℕ) (t : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m+1)) :=
  WithLp.toLp 2 (dir (List.ofFn id) t)

lemma ang_smooth (m : ℕ) : ContDiff ℝ 1 (ang m) := by
  exact ((WithLp.linearEquiv 2 ℝ (Fin (m+1) → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp
    (dir_smooth _)

lemma ang_surj (m : ℕ) (v : EuclideanSpace ℝ (Fin (m+1))) (hv : ‖v‖ = 1) :
    ∃ (ε : ℕ), ε ≤ 1 ∧ ∃ θ : Fin m → ℝ, v = (-1 : ℝ)^ε • ang m θ := by
  have hemi (w : EuclideanSpace ℝ (Fin (m+1))) (hw : ‖w‖ = 1) (hw₀ : 0 ≤ w.ofLp 0) : ∃ t, ang m t = w := by
    have hh : ∑ i, w.ofLp i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hw, one_pow]
    obtain ⟨t, ht⟩ := dir_surj (List.ofFn id) (List.nodup_ofFn.mpr Function.injective_id) w.ofLp hw₀ hh (by simp)
    exact ⟨t, congrArg (WithLp.toLp 2) ht⟩
  by_cases h : 0 ≤ v.ofLp 0
  · obtain ⟨t, ht⟩ := hemi v hv h
    exact ⟨0, by omega, t, by simpa using ht.symm⟩
  · have hh : 0 ≤ (-v).ofLp 0 := by change 0 ≤ -v.ofLp 0; linarith
    obtain ⟨t, ht⟩ := hemi (-v) (by simpa using hv) hh
    exact ⟨1, le_rfl, t, by simp [ht]⟩

noncomputable def matrices {m : ℕ} (a : Fin m → ℝ) : Fin (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Fin.cons (-1) (fun j => rot j (2 * Real.pi * (a j / 2)))

lemma matrices_orth {m : ℕ} (a : Fin m → ℝ) (i : Fin (m+1)) : (matrices a i).transpose * matrices a i = 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [matrices]
  · simp only [matrices, Fin.cons_succ, rot_trans, ← rot_add, neg_add_cancel, rot_zero]

lemma matrices_orbit {m : ℕ} (a : Fin m → ℝ) (j ε : ℕ) (hε : ε ≤ 1) :
    WithLp.toLp 2 ((List.ofFn (fun i => matrices a i ^ (2*j+ε))).prod.mulVec (Pi.single 0 1)) =
      (-1 : ℝ)^ε • ang m (fun i => ((2*j+ε : ℕ) : ℝ) * (a i/2)) := by
  let n := 2*j+ε
  change WithLp.toLp 2 ((List.ofFn (fun i => matrices a i ^ n)).prod.mulVec (Pi.single 0 1)) =
    (-1 : ℝ)^ε • ang m (fun i => (n : ℝ) * (a i/2))
  have h (i : Fin m) : matrices a i.succ ^ n = rot i (2 * Real.pi * ((n : ℝ) * (a i / 2))) := by
    simp only [matrices, Fin.cons_succ, rot_pow]
    congr 1; ring
  simp only [List.ofFn_succ, List.prod_cons, h, ← Matrix.mulVec_mulVec, ang, dir, List.map_ofFn]
  have hn : (-1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) ^ n = (-1) ^ ε := by
    simp [n, pow_add, pow_mul]
  rw [show matrices a 0 = -1 from rfl, hn]
  have hh : ε = 0 ∨ ε = 1 := by omega
  rcases hh with rfl | rfl
  · simp
  · simp [Matrix.neg_mulVec]

lemma angularEstimate {m : ℕ} (f : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m+1)))
    (hf : ContDiff ℝ 1 f) (per : ∀ t (z : Fin m → ℤ), f (fun i => t i + z i) = f t)
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r : ℝ), 1 ≤ r → ∀ x y : Fin m → ℝ, ∀ z : Fin m → ℤ,
      (∀ i, |x i - y i - z i| ≤ C/r) → dist (f x) (f y) ≤ L/r := by
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    (convex_closedBall (0 : Fin m → ℝ) (1+C)) (isCompact_closedBall _ _)
  refine ⟨(L : ℝ)*C, by positivity, ?_⟩
  intro r hr x y z h
  let b := fun i => ⌊y i⌋
  let u : Fin m → ℝ := fun i => x i - (z i : ℝ) - (b i : ℝ)
  let v : Fin m → ℝ := fun i => y i - (b i : ℝ)
  have hv (i : Fin m) : |v i| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (Int.fract_lt_one (y i)).le
  have huv (i : Fin m) : |u i - v i| ≤ C/r := by
    convert h i using 1
    congr 1
    dsimp [u,v]; ring
  have hr0 : 0 < r := by linarith
  have hCr : C/r ≤ C := div_le_self (by linarith) hr
  have hU : u ∈ Metric.closedBall (0 : Fin m → ℝ) (1+C) := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    rw [Real.norm_eq_abs, ← sub_add_cancel (u i) (v i)]
    exact (abs_add_le _ _).trans (by linarith [huv i, hv i])
  have hV : v ∈ Metric.closedBall (0 : Fin m → ℝ) (1+C) := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    rw [Real.norm_eq_abs]
    linarith [hv i]
  have hUV : dist u v ≤ C/r := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using huv i
  have hx : f x = f u := by
    convert per u (z+b) using 2
    funext i
    simp [u]
  have hy : f y = f v := by
    convert per v b using 2
    funext i
    simp [v]
  rw [hx, hy]
  calc _ ≤ (L : ℝ)*dist u v := hL.dist_le_mul u hU v hV
       _ ≤ (L : ℝ)*(C/r) := mul_le_mul_of_nonneg_left hUV (by positivity)
       _ = _ := by ring

lemma cover (m : ℕ) (a : Fin m → ℝ) (C : ℝ) (hC : 1 ≤ C)
    (net : ∀ (r : ℝ), 1 ≤ r →
      ∀ (t : ℝ) (x : Fin m → ℝ), ∃ (n : ℤ) (z : Fin m → ℤ),
        |(n : ℝ) - t| ≤ C * r ^ m ∧
        ∀ i, |(n : ℝ) * a i - x i - z i| ≤ C / r) :
    ∃ B : ℝ, ∀ x : EuclideanSpace ℝ (Fin (m+1)), ∃ n : ℕ,
      dist x ((n : ℝ) ^ (1 / ((m+1 : ℕ) : ℝ)) • WithLp.toLp 2
        ((List.ofFn (fun i => matrices a i ^ n)).prod.mulVec (Pi.single 0 1))) < B := by
  let f := ang m
  have per (t : Fin m → ℝ) (z : Fin m → ℤ) : f (fun i => t i + z i) = f t :=
    congrArg (WithLp.toLp 2) (dir_period (List.ofFn id) t z)
  obtain ⟨L, hL, lip⟩ := angularEstimate f (ang_smooth m) per C hC
  let H := 4*C+3
  have hH : 0 ≤ H := by dsimp [H]; linarith
  refine ⟨1 + H + (1+H)*L, ?_⟩
  intro x
  let r := ‖x‖
  by_cases hr : 1 ≤ r
  · have hp : 0 < r := by linarith
    let v := r⁻¹ • x
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      change r⁻¹ * r = 1
      exact inv_mul_cancel₀ hp.ne'
    obtain ⟨ε, hε, θ, hθ⟩ := ang_surj m v hv
    let t := r ^ (m+1) / 2 + (C+1) * r^m
    obtain ⟨q, z, ht, ha⟩ := net r hr t (fun i => θ i - (ε : ℝ) * (a i / 2))
    have ht := abs_le.mp ht
    have hq : (0 : ℝ) ≤ (q : ℝ) := by
      dsimp [t] at ht
      nlinarith [pow_nonneg hp.le (m+1), pow_nonneg hp.le m]
    let j := q.toNat
    have hj : (j : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hq : 0 ≤ q)
    let n := 2*j+ε
    let R := (n : ℝ) ^ (1 / ((m+1 : ℕ) : ℝ))
    have hn : (n : ℝ) = 2*(q : ℝ)+(ε : ℝ) := by push_cast [n, hj]; rfl
    have hε₁ : (ε : ℝ) ≤ 1 := by exact_mod_cast hε
    have hε₀ : 0 ≤ (ε : ℝ) := by positivity
    have hm : 1 ≤ r ^ m := one_le_pow₀ hr
    have hn₀ : r ^ (m+1) ≤ (n : ℝ) := by
      rw [hn]
      dsimp [t] at ht
      nlinarith [ht.1]
    have hn₁ : (n : ℝ) ≤ r ^ (m+1) + H * r ^ m := by
      rw [hn]
      dsimp [t] at ht
      dsimp [H]
      nlinarith [ht.2]
    have hpow : r ^ (m+1) + H * r ^ m ≤ (r+H) ^ (m+1) := by
      calc _ = r^m * (r+H) := by rw [pow_succ]; ring
           _ ≤ (r+H)^m * (r+H) := by gcongr; linarith
           _ = _ := (pow_succ _ _).symm
    have hroot (s : ℝ) (hs : 0 ≤ s) : (s ^ (m+1 : ℕ)) ^ (1 / ((m+1 : ℕ) : ℝ)) = s := by
      simpa only [one_div] using Real.pow_rpow_inv_natCast hs (Nat.succ_ne_zero m)
    have hmono {s u : ℝ} (hs : 0 ≤ s) (h : s ≤ u) :
        s ^ (1 / ((m+1 : ℕ) : ℝ)) ≤ u ^ (1 / ((m+1 : ℕ) : ℝ)) := Real.rpow_le_rpow hs h (by positivity)
    have hR₀ : r ≤ R := by
      have h := hmono (pow_nonneg hp.le _) hn₀
      rw [hroot r hp.le] at h
      exact h
    have hR₁ : R ≤ r + H := by
      have h := hmono (Nat.cast_nonneg n) (hn₁.trans hpow)
      rw [hroot (r+H) (by positivity)] at h
      exact h
    let y := fun i => (n : ℝ) * (a i / 2)
    have huv : dist (f y) (f θ) ≤ L/r := by
      apply lip r hr y θ z
      intro i
      convert ha i using 1
      congr 1
      simp only [y, hn]; ring
    let u := (-1 : ℝ)^ε • f y
    have huv' : dist v u ≤ L/r := by
      rw [dist_comm, hθ, show u = (-1 : ℝ)^ε • f y from rfl, dist_smul₀]
      simpa [norm_pow] using huv
    refine ⟨n, ?_⟩
    rw [show x = r • v by simp [v, smul_smul, mul_inv_cancel₀ hp.ne'], show WithLp.toLp 2
        ((List.ofFn fun i => matrices a i ^ n).prod.mulVec (Pi.single 0 1)) = u from matrices_orbit a j ε hε]
    change dist (r • v) (R • u) < _
    have hrx : dist (r • v) (R • v) = R-r := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hR₀)]
      ring
    have hRx : dist (R • v) (R • u) ≤ (1+H)*L := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (hp.le.trans hR₀)]
      calc _ ≤ R*(L/r) := mul_le_mul_of_nonneg_left huv' (hp.le.trans hR₀)
           _ ≤ (r+H)*(L/r) := mul_le_mul_of_nonneg_right hR₁ (by positivity)
           _ = (1 + H/r)*L := by field_simp
           _ ≤ (1+H)*L := by gcongr; exact div_le_self hH hr
    linarith [dist_triangle (r • v) (R • v) (R • u)]
  · refine ⟨0, ?_⟩
    rw [Nat.cast_zero, Real.zero_rpow (by positivity : 1 / ((m+1 : ℕ) : ℝ) ≠ 0), zero_smul, dist_zero_right]
    have h := mul_nonneg (show 0 ≤ 1+H by positivity) hL
    change r < _
    linarith

end OMA.Mo74046

theorem OMA.solution : type_of% @OMA.S_mo_74046.main := by
  intro d hd
  cases d with
  | zero => omega
  | succ m =>
    obtain ⟨a, C, hC, net⟩ := OMA.Mo74046.torusNet m
    exact ⟨m+1, OMA.Mo74046.matrices a, OMA.Mo74046.matrices_orth a, OMA.Mo74046.cover m a C hC net⟩
