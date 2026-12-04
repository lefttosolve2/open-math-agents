import OMAStatements.S_mo_492567

open OMA.S_mo_492567
open scoped BigOperators

lemma oma_extension {K L : Type*} [Field K] [Field L] [Algebra K L]
    (w : Valuation K (WithZero (Multiplicative ℤ))) :
    ∃ S : ValuationSubring L, w.HasExtension S.valuation := by
  haveI : IsLocalRing w.valuationSubring.toSubring := w.valuationSubring.isLocalRing
  let f := (algebraMap K L).comp w.valuationSubring.toSubring.subtype
  obtain ⟨S, hS, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨S, ⟨?_⟩⟩
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  change w x ≤ 1 ↔ S.valuation (algebraMap K L x) ≤ 1
  rw [S.valuation_le_one_iff]
  constructor
  · intro hx
    exact hS ⟨x, hx⟩
  · intro hx
    by_contra! he
    have hi : w x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ he
    let y : w.valuationSubring.toSubring := ⟨x⁻¹, hi.le⟩
    have hy : ¬ IsUnit y := by
      intro H
      exact hi.ne ((Valuation.integer.integers w).one_of_isUnit H)
    have hh : ¬ IsUnit ((f.codRestrict S.toSubring hS) y) := fun H => hy (hloc.map_nonunit _ H)
    apply hh
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L x, hx⟩, Subtype.ext ?_⟩
    change algebraMap K L x⁻¹ * algebraMap K L x = 1
    rw [← map_mul, inv_mul_cancel₀ (by intro h; simp [h] at he), map_one]

lemma oma_max_twice {L G : Type*} [Field L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) {s : Finset ℕ} {f : ℕ → L} {i : ℕ} (hi : i ∈ s)
    (hvi : v (f i) ≠ 0) (h : ∑ j ∈ s, f j = 0) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ v (f a) ≠ 0 ∧ v (f a) = v (f b) := by
  classical
  obtain ⟨a, ha, ham⟩ := Finset.exists_max_image s (fun j => v (f j)) ⟨i, hi⟩
  have hap : 0 < v (f a) := lt_of_lt_of_le (pos_iff_ne_zero.mpr hvi) (ham i hi)
  by_contra! hn
  have hlt : v (∑ j ∈ s.erase a, f j) < v (f a) := by
    apply v.map_sum_lt hap.ne'
    intro b hb
    have hb' := Finset.mem_erase.mp hb
    exact lt_of_le_of_ne (ham b hb'.2) (fun e => hn a ha b hb'.2 (Ne.symm hb'.1) hap.ne' e.symm)
  have hs := Finset.sum_erase_add s f ha
  rw [h, add_eq_zero_iff_eq_neg] at hs
  rw [hs, v.map_neg] at hlt
  exact (lt_irrefl _ hlt)

lemma oma_power_from_base {K L G : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) {x : L} (hx : x ≠ 0) :
    ∃ (n : ℕ) (r : K), 0 < n ∧ v x ^ n = v (algebraMap K L r) := by
  let p := minpoly K x
  have hp : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) x)
  have hs : ∑ j ∈ Finset.range (p.natDegree + 1), (algebraMap K L (p.coeff j)) * x ^ j = 0 := by
    simpa [Polynomial.aeval_eq_sum_range, Algebra.smul_def, p] using minpoly.aeval K x
  obtain ⟨a, _, b, _, hab, ha, he⟩ := oma_max_twice v (Finset.self_mem_range_succ p.natDegree)
    (by simp [hp.coeff_natDegree, (v.ne_zero_iff).2 hx]) hs
  simp only [map_mul, map_pow] at he ha
  have hxa : v x ≠ 0 := (v.ne_zero_iff).2 hx
  have hn₁ : v (algebraMap K L (p.coeff a)) ≠ 0 := (mul_ne_zero_iff.mp ha).1
  have hn₂ : v (algebraMap K L (p.coeff b)) ≠ 0 := (mul_ne_zero_iff.mp (he ▸ ha)).1
  have hform : ∀ {i j : ℕ}, j < i → v (algebraMap K L (p.coeff i)) ≠ 0 →
      v (algebraMap K L (p.coeff i)) * v x ^ i = v (algebraMap K L (p.coeff j)) * v x ^ j →
      v x ^ (i-j) = v (algebraMap K L (p.coeff j / p.coeff i)) := by
    intro i j hij hni hij'
    rw [map_div₀, map_div₀, pow_sub₀ _ hxa hij.le, ← div_eq_mul_inv]
    apply (div_eq_div_iff (pow_ne_zero _ hxa) hni).2
    exact (mul_comm _ _).trans hij'
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨b-a, _, Nat.sub_pos_of_lt hlt, hform hlt hn₂ he.symm⟩
  · exact ⟨a-b, _, Nat.sub_pos_of_lt hgt, hform hgt hn₁ he⟩

lemma oma_normal_extension {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (w : Valuation K (WithZero (Multiplicative ℤ)))
    (t : K) (ht : ∀ k : ℤ, w (t ^ k) = WithZero.exp k) :
    ∃ v : Valuation L NNReal, ∀ z k, w z = WithZero.exp k →
      (v (algebraMap K L z) : ℝ) = (2 : ℝ) ^ k := by
  obtain ⟨S, hS⟩ := oma_extension (L := L) w
  let u := S.valuation
  haveI : w.HasExtension u := hS
  have hre : ∀ (z : K) (k : ℤ), w z = WithZero.exp k →
      u (algebraMap K L z) = u (algebraMap K L t) ^ k := by
    intro z k hz
    simpa only [map_zpow₀] using (Valuation.HasExtension.val_map_eq_iff w u z (t ^ k)).2
      (hz.trans (ht k).symm)
  have ht₁ : 1 < w t := by
    rw [← zpow_one t, ht]
    exact WithZero.exp_lt_exp.mpr (show (0 : ℤ) < 1 by norm_num)
  have hu₁ : 1 < u (algebraMap K L t) := by
    simpa using (Valuation.HasExtension.val_map_lt_iff w u 1 t).2 (by simpa using ht₁)
  have hpos : ∀ x : S.ValueGroup, 1 < x → ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
      x ^ n = u (algebraMap K L t) ^ k := by
    intro x hx
    obtain ⟨y, hy⟩ := S.valuation_surjective x
    change u y = x at hy
    have hyn : y ≠ 0 := by
      rintro rfl
      simpa using hx.trans_eq hy.symm
    obtain ⟨n, r, hn, hr⟩ := oma_power_from_base (K := K) u hyn
    rw [hy] at hr
    have hr₁ : 1 < w r := by
      simpa using (Valuation.HasExtension.val_map_lt_iff w u 1 r).1
        (by simpa [← hr] using (one_lt_pow₀ hx hn.ne' : 1 < x ^ n))
    obtain ⟨k, hk⟩ : ∃ k : ℤ, w r = WithZero.exp k := by
      have hne : w r ≠ 0 := ((zero_lt_one : (0 : WithZero (Multiplicative ℤ)) < 1).trans hr₁).ne'
      exact ⟨Multiplicative.toAdd (WithZero.unzero hne), by simp [WithZero.exp]⟩
    have hk₁ : 0 < k := WithZero.exp_lt_exp.mp (hk ▸ hr₁)
    lift k to ℕ using hk₁.le
    exact ⟨n, k, hn, by exact_mod_cast hk₁, by simpa using hr.trans (hre r k hk)⟩
  haveI : MulArchimedean S.ValueGroup := ⟨by
    intro x y hy
    by_cases hx : x ≤ 1
    · exact ⟨0, by simpa⟩
    obtain ⟨n, k, hn, _, hk⟩ := hpos x (lt_of_not_ge hx)
    obtain ⟨m, l, _, hl, hm⟩ := hpos y hy
    have hle := (le_self_pow₀ hu₁.le hl.ne').trans_eq hm.symm
    refine ⟨m * k, ?_⟩
    rw [pow_mul]
    exact (le_self_pow₀ (le_of_lt (lt_of_not_ge hx)) hn.ne').trans (hk.trans_le (pow_le_pow_left' hle _))⟩
  haveI : u.IsNontrivial := Valuation.IsNontrivial_iff_exists_one_lt.mpr ⟨_, hu₁⟩
  have hrank : Nonempty u.RankOne := Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
    (MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono)
  letI : u.RankOne := Classical.choice hrank
  let h := Valuation.RankOne.hom u
  let u₀ : Valuation L NNReal := Valuation.map h (Valuation.RankOne.strictMono u).monotone u.restrict
  let b := u₀ (algebraMap K L t)
  have hb : 1 < b := by
    change 1 < h (u.restrict (algebraMap K L t))
    have hp : u.restrict 1 < u.restrict (algebraMap K L t) := by
      apply MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt.mp
      simpa only [Valuation.embedding_restrict, map_one] using hu₁
    simpa only [map_one] using (Valuation.RankOne.strictMono u) hp
  let c : ℝ := Real.log 2 / Real.log (b : ℝ)
  have hbR : 1 < (b : ℝ) := by exact_mod_cast hb
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) hlog
  let f : NNReal →*₀ NNReal :=
    { toFun := fun y => y ^ c
      map_zero' := NNReal.zero_rpow hc.ne'
      map_one' := NNReal.one_rpow _
      map_mul' := fun _ _ => NNReal.mul_rpow }
  let v : Valuation L NNReal := Valuation.map f (fun _ _ hxy => NNReal.rpow_le_rpow hxy hc.le) u₀
  have hbpow : (b : ℝ) ^ c = 2 := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hbR)]
    dsimp [c]
    rw [show Real.log (b : ℝ) * (Real.log 2 / Real.log (b : ℝ)) = Real.log 2 by field_simp [hlog.ne']]
    exact Real.exp_log (by norm_num)
  refine ⟨v, fun z k hz => ?_⟩
  have he : u₀ (algebraMap K L z) = b ^ k := by
    have he' : u.restrict (algebraMap K L z) = u.restrict (algebraMap K L t) ^ k := by
      apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
      simpa using hre z k hz
    change h (u.restrict (algebraMap K L z)) = h (u.restrict (algebraMap K L t)) ^ k
    rw [he', map_zpow₀]
  have hvt : v (algebraMap K L t) = 2 := NNReal.eq hbpow
  have hvz : v (algebraMap K L z) = v (algebraMap K L t) ^ k := by
    change f (u₀ (algebraMap K L z)) = f b ^ k
    rw [he, map_zpow₀]
  rw [hvz, hvt, NNReal.coe_zpow]
  norm_num

lemma oma_t (F : Type*) [Field F] [DecidableEq (RatFunc F)] (k : ℤ) :
    (Valued.v : Valuation (RatFunc.CompletionAtInfty F) (WithZero (Multiplicative ℤ)))
      ((algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F) RatFunc.X) ^ k) = WithZero.exp k := by
  rw [← map_zpow₀]
  letI : Valued (RatFunc F) (WithZero (Multiplicative ℤ)) := RatFunc.inftyValued F
  exact (RatFunc.valuedCompletionAtInfty.def F).trans
    ((Valued.extensionValuation_apply_coe ((RatFunc.X : RatFunc F) ^ k)).trans
      (RatFunc.inftyValuation.X_zpow F k))

lemma oma_local (F : Type*) [Field F] [DecidableEq (RatFunc F)] :
    ∃ v : Valuation (AlgebraicClosure (RatFunc.CompletionAtInfty F)) NNReal,
      ∀ (z : RatFunc.CompletionAtInfty F) (k : ℤ),
        (Valued.v : Valuation _ (WithZero (Multiplicative ℤ))) z = WithZero.exp k →
        (v (algebraMap _ (AlgebraicClosure (RatFunc.CompletionAtInfty F)) z) : ℝ) = (2 : ℝ) ^ k :=
  oma_normal_extension (K := RatFunc.CompletionAtInfty F) Valued.v
    (algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F) RatFunc.X) (oma_t F)

universe u

lemma oma_counter (h : type_of% @OMA.S_mo_492567.main.{u}) : False := by
  classical
  let F := ULift.{u,0} (ZMod 2)
  letI : DecidableEq (RatFunc F) := Classical.decEq _
  let A := AlgebraicClosure (RatFunc F)
  obtain ⟨v, hv⟩ := oma_local F
  letI := omegaAlgebra F v
  have hq : Fintype.card F = 2 := by simp [F, ZMod.card]
  let a : Fin 2 × Fin 2 → A := fun ij => if ij.1 = ij.2 then 1 else 0
  let K := IntermediateField.adjoin (RatFunc F) (Set.range a)
  let aK : Fin 2 × Fin 2 → K := fun ij =>
    ⟨a ij, IntermediateField.subset_adjoin _ _ (Set.mem_range_self ij)⟩
  have hk : K = ⊥ := by
    apply bot_unique
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨ij,rfl⟩
    by_cases e : ij.1 = ij.2 <;> simp [a,e]
  have hfd : FiniteDimensional (RatFunc F) K := by rw [hk]; infer_instance
  have hzero : omegaNorm F v 0 = 0 := by simp [omegaNorm]
  have hone : omegaNorm F v 1 = 1 := by simp [omegaNorm]
  have ha : ∀ (ij : Fin 2 × Fin 2) (b : v.Completion),
      Polynomial.IsRoot ((minpoly (RatFunc F) (a ij)).map (algebraMap (RatFunc F) v.Completion)) b →
      omegaNorm F v b ≤ Real.rpow (Fintype.card F : ℝ) 0 := by
    intro ij b hroot
    change omegaNorm F v b ≤ (Fintype.card F : ℝ) ^ (0 : ℝ)
    rw [Real.rpow_zero]
    by_cases e : ij.1 = ij.2
    · have hb : b = 1 := by
        simpa [a,e,minpoly.one,Polynomial.IsRoot,sub_eq_zero] using hroot
      simp [hb, hone]
    · have hb : b = 0 := by
        simpa [a,e,minpoly.zero,Polynomial.IsRoot] using hroot
      simp [hb, hzero]
  have hab : Fintype.card F ^ (0 * Module.finrank (RatFunc F) K * 2) < 2 * (0 + 1) := by norm_num
  have hv' : ∀ (z : RatFunc.CompletionAtInfty F) (k : ℤ),
      (Valued.v : Valuation _ (WithZero (Multiplicative ℤ))) z = WithZero.exp k →
      (v (algebraMap _ (AlgebraicClosure (RatFunc.CompletionAtInfty F)) z) : ℝ) =
        (Fintype.card F : ℝ) ^ k := by simpa [hq] using hv
  obtain ⟨x, hxdeg, ⟨j, hj⟩, hx⟩ := @h F _ _ v hv' 2 2 (by norm_num) (by norm_num) a 0 ha hfd 0 0 hab
  have hxa : x j = 1 := by
    have hz : (x j).natDegree = 0 := Nat.eq_zero_of_le_zero (Polynomial.natDegree_le_of_degree_le (hxdeg j))
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hz
    have hn : c ≠ 0 := by intro h0; exact hj (by simpa [h0] using hc.symm)
    have hz2 : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
    have hc1 : c = 1 := by
      rcases hz2 c.down with hd | hd
      · exact (hn (ULift.ext _ _ hd)).elim
      · exact ULift.ext _ _ hd
    simpa [hc1] using hc.symm
  let H := K →ₐ[RatFunc F] v.Completion
  let τ : H := (Algebra.ofId (RatFunc F) v.Completion).comp
    ((IntermediateField.botEquiv (RatFunc F) A).toAlgHom.comp (IntermediateField.inclusion hk.le))
  haveI : Nonempty H := ⟨τ⟩
  have hdiag (σ : H) (i j' : Fin 2) : σ (aK (i,j')) = if i = j' then 1 else 0 := by
    by_cases e : i = j'
    · have he : aK (i,j') = 1 := by apply Subtype.ext; simp [aK,a,e]
      rw [if_pos e, he, map_one]
    · have he : aK (i,j') = 0 := by apply Subtype.ext; simp [aK,a,e]
      rw [if_neg e, he, map_zero]
  have hs : (⨆ (σ : H) (i' : Fin 2) (j' : Fin 2), omegaNorm F v (σ (aK (i', j')))) ≤ 1 := by
    apply ciSup_le; intro σ
    apply ciSup_le; intro i'
    apply ciSup_le; intro j'
    rw [hdiag]
    split <;> simp [hone,hzero]
  have hh := hx τ j
  change omegaNorm F v (∑ j' : Fin 2, τ (aK (j,j')) *
    algebraMap (RatFunc F) v.Completion (algebraMap (Polynomial F) (RatFunc F) (x j'))) ≤
    (Fintype.card F : ℝ) ^ ((0 : ℤ) - 0 - 1) * _ at hh
  simp only [hdiag, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hxa,
    map_one, hone, hq, Nat.cast_ofNat, sub_zero, zero_sub, zpow_neg_one] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2 : ℝ)⁻¹))
  norm_num at ht

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492567.main) := by
  intro h
  exact oma_counter h
