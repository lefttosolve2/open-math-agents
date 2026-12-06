import OMAStatements.S_mo_232980

open UpperHalfPlane ModularForm MatrixGroups PowerSeries
open scoped Pointwise

namespace OMA.S_mo_232980

def IsI (p : ℕ) (x : ℂ) : Prop := ∃ a : ℤ, ∃ e : ℕ, x * (p : ℂ) ^ e = a

lemma IsI.int (p : ℕ) (a : ℤ) : IsI p a := ⟨a, 0, by simp⟩

lemma IsI.zero (p : ℕ) : IsI p 0 := ⟨0, 0, by simp⟩

lemma IsI.add {p : ℕ} {x y : ℂ} (hx : IsI p x) (hy : IsI p y) : IsI p (x + y) := by
  obtain ⟨a, e, ha⟩ := hx
  obtain ⟨b, f, hb⟩ := hy
  refine ⟨a * p ^ f + b * p ^ e, e + f, ?_⟩
  push_cast
  rw [← ha, ← hb]; ring

lemma IsI.mul {p : ℕ} {x y : ℂ} (hx : IsI p x) (hy : IsI p y) : IsI p (x * y) := by
  obtain ⟨a, e, ha⟩ := hx
  obtain ⟨b, f, hb⟩ := hy
  refine ⟨a * b, e + f, ?_⟩
  push_cast
  rw [← ha, ← hb]; ring

lemma IsI.neg {p : ℕ} {x : ℂ} (hx : IsI p x) : IsI p (-x) := by
  obtain ⟨a, e, ha⟩ := hx
  exact ⟨-a, e, by push_cast; rw [← ha]; ring⟩

lemma IsI.sub {p : ℕ} {x y : ℂ} (hx : IsI p x) (hy : IsI p y) : IsI p (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma IsI.pinv {p : ℕ} (hp : p ≠ 0) (e : ℕ) : IsI p (((p : ℂ) ^ e)⁻¹) :=
  ⟨1, e, by
    have : ((p : ℂ) ^ e) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
    field_simp; simp⟩

lemma IsI.ppow (p : ℕ) (e : ℕ) : IsI p ((p : ℂ) ^ e) := ⟨p ^ e, 0, by simp⟩

lemma IsI.sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsI p (f i)) :
    IsI p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsI.zero p
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

def Ser (p : ℕ) (P : PowerSeries ℂ) : Prop := ∀ n, IsI p (coeff n P)

lemma Ser.add {p : ℕ} {P Q : PowerSeries ℂ} (hP : Ser p P) (hQ : Ser p Q) : Ser p (P + Q) :=
  fun n => by simpa using (hP n).add (hQ n)

lemma Ser.sub {p : ℕ} {P Q : PowerSeries ℂ} (hP : Ser p P) (hQ : Ser p Q) : Ser p (P - Q) :=
  fun n => by simpa using (hP n).sub (hQ n)

lemma Ser.smul {p : ℕ} {c : ℂ} {P : PowerSeries ℂ} (hc : IsI p c) (hP : Ser p P) :
    Ser p (c • P) := fun n => by simpa using hc.mul (hP n)

lemma Ser.mul {p : ℕ} {P Q : PowerSeries ℂ} (hP : Ser p P) (hQ : Ser p Q) : Ser p (P * Q) := by
  intro n
  rw [coeff_mul]
  exact IsI.sum _ _ fun i _ => (hP _).mul (hQ _)

lemma Ser.map (p : ℕ) (P : PowerSeries ℤ) : Ser p (PowerSeries.map (Int.castRingHom ℂ) P) :=
  fun n => by simpa using IsI.int p (coeff n P)

lemma Ser.one (p : ℕ) : Ser p 1 := by
  simpa using Ser.map p 1

/-- division lemma, bounded version -/
lemma div_aux {p : ℕ} (B V : PowerSeries ℂ) (m N : ℕ) (hV0 : ∀ j < m, coeff j V = 0)
    (hV1 : coeff m V = 1) (hV : Ser p V) (hBV : ∀ n ≤ N, IsI p (coeff (n + m) (B * V))) :
    ∀ n ≤ N, IsI p (coeff n B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have key : coeff (n + m) (B * V) =
        (∑ i ∈ Finset.range (n + m + 1), if i < n then coeff i B * coeff (n + m - i) V else 0)
          + coeff n B := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have : ∀ i ∈ Finset.range (n + m + 1), coeff i B * coeff (n + m - i) V =
          (if i < n then coeff i B * coeff (n + m - i) V else 0) + (if i = n then coeff n B else 0) := by
        intro i hi
        simp only [Finset.mem_range] at hi
        rcases lt_trichotomy i n with h | h | h
        · simp [h, h.ne]
        · subst h; simp [hV1]
        · have : n + m - i < m := by omega
          simp [hV0 _ this, h.ne', not_lt.mpr h.le]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have h1 := hBV n hn
    rw [key] at h1
    have h2 : IsI p (∑ i ∈ Finset.range (n + m + 1),
        if i < n then coeff i B * coeff (n + m - i) V else 0) := by
      apply IsI.sum
      intro i _
      split_ifs with h
      · exact (ih i h (by omega)).mul (hV _)
      · exact IsI.zero p
    simpa using h1.sub h2

lemma div_full {p : ℕ} (B V : PowerSeries ℂ) (m : ℕ) (hV0 : ∀ j < m, coeff j V = 0)
    (hV1 : coeff m V = 1) (hV : Ser p V) (hBV : Ser p (B * V)) : Ser p B :=
  fun n => div_aux B V m n hV0 hV1 hV (fun _ _ => hBV _) n le_rfl

end OMA.S_mo_232980


namespace OMA.S_mo_232980

lemma bern4 : bernoulli 4 = -1/30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

lemma bern6 : bernoulli 6 = 1/42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  simp [Finset.sum_range_succ, bernoulli'_four, h5, bernoulli'_three, bernoulli'_two,
    bernoulli'_one, bernoulli'_zero, Nat.choose]
  norm_num

/-- σ-series shifted -/
noncomputable def sigS (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (ArithmeticFunction.sigma k (n + 1) : ℤ)

lemma dvd12 (n : ℕ) : (12 : ℤ) ∣ 5 * (ArithmeticFunction.sigma 3 n : ℤ) + 7 * ArithmeticFunction.sigma 5 n := by
  have h : (12 : ℕ) ∣ 5 * ArithmeticFunction.sigma 3 n + 7 * ArithmeticFunction.sigma 5 n := by
    rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.dvd_sum
    intro d _
    rw [Nat.dvd_iff_mod_eq_zero]
    have := Nat.mod_lt d (show 12 > 0 by norm_num)
    interval_cases h : d % 12 <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  exact_mod_cast h

noncomputable def CS : PowerSeries ℤ :=
  PowerSeries.mk fun n => (5 * (ArithmeticFunction.sigma 3 (n + 1) : ℤ) + 7 * ArithmeticFunction.sigma 5 (n + 1)) / 12

lemma CS_eq : 12 * CS = 5 * sigS 3 + 7 * sigS 5 := by
  ext n
  simp only [CS, sigS, map_add]
  rw [show (12 : PowerSeries ℤ) = C (12 : ℤ) by simp, show (5 : PowerSeries ℤ) = C (5 : ℤ) by simp,
    show (7 : PowerSeries ℤ) = C (7 : ℤ) by simp]
  simp only [coeff_C_mul, coeff_mk]
  exact Int.mul_ediv_cancel' (dvd12 _)

noncomputable def DS : PowerSeries ℤ :=
  X * (CS + 100 * X * sigS 3 ^ 2 + 8000 * X ^ 2 * sigS 3 ^ 3 - 147 * X * sigS 5 ^ 2)

lemma DS_eq : (1 + 240 * X * sigS 3) ^ 3 - (1 - 504 * X * sigS 5) ^ 2 = 1728 * DS := by
  unfold DS
  linear_combination (-144 * X) * CS_eq

noncomputable def mapC : PowerSeries ℤ →+* PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ)

lemma E4_q : qExpansion 1 (E (k := 4) (by norm_num)) = mapC (1 + 240 * X * sigS 3) := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff _ (by decide)]
  rcases n with _ | n
  · simp [mapC]
  · simp only [mapC, map_add, map_one, map_mul, map_ofNat, map_X]
    rw [mul_assoc]
    rw [← map_ofNat C 240, coeff_C_mul, coeff_succ_X_mul, coeff_map, sigS, coeff_mk]
    simp [bern4]
    norm_num

lemma E6_q : qExpansion 1 (E (k := 6) (by norm_num)) = mapC (1 - 504 * X * sigS 5) := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff _ (by decide)]
  rcases n with _ | n
  · simp [mapC]
  · simp only [mapC, map_sub, map_one, map_mul, map_ofNat, map_X]
    rw [mul_assoc]
    rw [← map_ofNat C 504, coeff_C_mul, coeff_succ_X_mul, coeff_map, sigS, coeff_mk]
    simp [bern6]
    norm_num

end OMA.S_mo_232980


namespace OMA.S_mo_232980

lemma one_mem_SL : (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_SL2Z]; exact AddSubgroup.mem_zmultiples 1

lemma qexp_const_fun (c : ℂ) : qExpansion 1 (Function.const ℍ c) = C c := by
  have h1 : Function.const ℍ c = c • ⇑(1 : ModularForm 𝒮ℒ 0) := by
    funext z; simp
  rw [h1, ModularForm.qExpansion_smul (by norm_num) one_mem_SL]
  have : ⇑(1 : ModularForm 𝒮ℒ 0) = (1 : ℍ → ℂ) := by funext z; simp
  rw [this, qExpansion_one]
  simp [smul_eq_C_mul]

lemma qexp_weight0 {w : ℤ} (hw : w = 0) (F : ModularForm 𝒮ℒ w) : ∃ c : ℂ, qExpansion 1 F = C c := by
  subst hw
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const F
  exact ⟨c, by rw [hc, qexp_const_fun]⟩

noncomputable def E4 : ModularForm 𝒮ℒ 4 := E (k := 4) (by norm_num)
noncomputable def E6 : ModularForm 𝒮ℒ 6 := E (k := 6) (by norm_num)

lemma E4_q' : qExpansion 1 E4 = mapC (1 + 240 * X * sigS 3) := E4_q
lemma E6_q' : qExpansion 1 E6 = mapC (1 - 504 * X * sigS 5) := E6_q

noncomputable def G12 : ModularForm 𝒮ℒ 12 :=
  mcast (by norm_num) (E4.mul (E4.mul E4)) rfl - mcast (by norm_num) (E6.mul E6) rfl

lemma G12_q : qExpansion 1 G12 = 1728 * mapC DS := by
  have h := congrArg mapC DS_eq
  simp only [map_sub, map_pow, map_mul, map_ofNat] at h
  rw [G12, FunLike.coe_sub, ModularForm.qExpansion_sub (by norm_num) one_mem_SL,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul (by norm_num) one_mem_SL,
    ModularForm.qExpansion_mul (by norm_num) one_mem_SL,
    ModularForm.qExpansion_mul (by norm_num) one_mem_SL, E4_q', E6_q']
  rw [← h]
  simp only [map_sub, map_add, map_one, map_mul, map_ofNat]
  ring

lemma DS_coeff0 : coeff 0 DS = 0 := by simp [DS]

lemma DS_coeff1 : coeff 1 DS = 1 := by
  rw [DS, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
  simp [CS, sigS, mul_assoc, coeff_zero_eq_constantCoeff]

lemma Delta_q : qExpansion 1 discriminant = mapC DS := by
  have h0 : coeff 0 (qExpansion 1 G12) = 0 := by
    rw [G12_q, show (1728 : PowerSeries ℂ) = C 1728 from (map_ofNat C 1728).symm, coeff_C_mul]
    simp [mapC, DS_coeff0]
  have h := ModularForm.qExpansion_eq_qExpansion_discriminant_mul G12 h0
  obtain ⟨c, hc⟩ := qexp_weight0 (by norm_num) (CuspForm.discriminantEquiv (G12.toCuspForm h0))
  rw [hc, G12_q] at h
  have hc1 : c = 1728 := by
    have := congrArg (coeff 1) h
    rw [show (1728 : PowerSeries ℂ) = C 1728 from (map_ofNat C 1728).symm, coeff_C_mul,
      mul_comm (qExpansion 1 _), coeff_C_mul, discriminant_qExpansion_coeff_one] at this
    simpa [mapC, DS_coeff1] using this.symm
  rw [hc1, mul_comm, show (1728 : PowerSeries ℂ) = C 1728 from (map_ofNat C 1728).symm] at h
  have hne : (C (1728 : ℂ)) ≠ 0 := by simp
  exact (mul_right_cancel₀ hne h).symm

lemma Delta_ser (p : ℕ) : Ser p (qExpansion 1 discriminant) := by
  rw [Delta_q]; exact Ser.map p DS

end OMA.S_mo_232980


namespace OMA.S_mo_232980

lemma Eexists (p : ℕ) : ∀ w : ℕ, Even w → w ≠ 2 →
    ∃ E : ModularForm 𝒮ℒ (w : ℤ), coeff 0 (qExpansion 1 E) = 1 ∧ Ser p (qExpansion 1 E) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw h2
    by_cases h0 : w = 0
    · subst h0
      have : ⇑(1 : ModularForm 𝒮ℒ 0) = (1 : ℍ → ℂ) := by funext z; simp
      refine ⟨mcast (by simp) (1 : ModularForm 𝒮ℒ 0) rfl, ?_, ?_⟩
      · rw [ModularForm.qExpansion_mcast, this, qExpansion_one]; simp
      · rw [ModularForm.qExpansion_mcast, this, qExpansion_one]; exact Ser.one p
    by_cases h4 : w = 4
    · subst h4
      refine ⟨E4, ?_, ?_⟩
      · rw [E4_q']; simp [mapC]
      · rw [E4_q']; exact Ser.map _ _
    by_cases h6 : w = 6
    · subst h6
      refine ⟨E6, ?_, ?_⟩
      · rw [E6_q']; simp [mapC]
      · rw [E6_q']; exact Ser.map _ _
    have h8 : 8 ≤ w := by
      obtain ⟨r, hr⟩ := hw; omega
    obtain ⟨E', h1, h2'⟩ := ih (w - 4) (by omega) (by obtain ⟨r, hr⟩ := hw; exact ⟨r - 2, by omega⟩)
      (by omega)
    refine ⟨mcast (by omega) (E4.mul E') rfl, ?_, ?_⟩
    · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul (by norm_num) one_mem_SL,
        PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h1, E4_q']
      simp [mapC]
    · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul (by norm_num) one_mem_SL, E4_q']
      exact (Ser.map _ _).mul h2'

lemma ser_of_coe_zero {p : ℕ} {f : ℍ → ℂ} (h : f = 0) : Ser p (qExpansion 1 f) := by
  rw [h, qExpansion_zero]; intro n; simpa using IsI.zero p

lemma L1 (p : ℕ) : ∀ N : ℕ, ∀ w : ℤ, w ≤ 12 * N → ∀ F : ModularForm 𝒮ℒ w,
    (∀ n ≤ N, IsI p (coeff n (qExpansion 1 F))) → Ser p (qExpansion 1 F) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro w hwN F hF
  by_cases hneg : w < 0
  · exact ser_of_coe_zero (ModularFormClass.levelOne_neg_weight_eq_zero hneg F)
  rcases Int.even_or_odd w with hev | hodd
  swap
  · rw [ModularForm.levelOne_odd_weight_eq_zero hodd F]
    exact ser_of_coe_zero (by funext z; simp)
  by_cases hw0 : w = 0
  · obtain ⟨c, hc⟩ := qexp_weight0 hw0 F
    have hc0 := hF 0 (Nat.zero_le _)
    rw [hc] at hc0 ⊢
    intro n
    rcases n with _ | n
    · simpa using hc0
    · simpa [coeff_C] using IsI.zero p
  by_cases hw2 : w = 2
  · subst hw2
    have := (rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero) F
    rw [this]; exact ser_of_coe_zero (by funext z; simp)
  -- generic case
  set m := w.toNat with hm
  have hwm : w = (m : ℤ) := by omega
  have hmev : Even m := by
    obtain ⟨r, hr⟩ := hev; exact ⟨r.toNat, by omega⟩
  obtain ⟨E0, hE1, hEs⟩ := Eexists p m hmev (by omega)
  set E' : ModularForm 𝒮ℒ w := mcast hwm.symm E0 rfl with hE'
  have hE'q : qExpansion 1 E' = qExpansion 1 E0 := ModularForm.qExpansion_mcast _ _ _
  set c0 := coeff 0 (qExpansion 1 F) with hc0
  set G : ModularForm 𝒮ℒ w := F - c0 • E' with hG
  have hGq : qExpansion 1 G = qExpansion 1 F - c0 • qExpansion 1 E0 := by
    rw [hG, FunLike.coe_sub, ModularForm.qExpansion_sub (by norm_num) one_mem_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul (by norm_num) one_mem_SL, hE'q]
  have hG0 : coeff 0 (qExpansion 1 G) = 0 := by
    rw [hGq]; simp only [map_sub, PowerSeries.coeff_smul, hE1, smul_eq_mul, mul_one, hc0, sub_self]
  have hdec := ModularForm.qExpansion_eq_qExpansion_discriminant_mul G hG0
  set F' := CuspForm.discriminantEquiv (G.toCuspForm hG0)
  have hN : 1 ≤ N := by
    by_contra h
    have : N = 0 := by omega
    subst this; omega
  have hF'part : ∀ n ≤ N - 1, IsI p (coeff n (qExpansion 1 F')) := by
    apply div_aux (qExpansion 1 F') (qExpansion 1 discriminant) 1 (N - 1)
    · intro j hj
      have : j = 0 := by omega
      subst this
      have := discriminant_qExpansion_order
      exact PowerSeries.coeff_of_lt_order 0 (by rw [this]; norm_num)
    · exact discriminant_qExpansion_coeff_one
    · exact Delta_ser p
    · intro n hn
      rw [mul_comm, ← hdec, hGq]
      simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul]
      exact (hF (n + 1) (by omega)).sub ((hF 0 (by omega)).mul (hEs (n+1)))
  have hF's : Ser p (qExpansion 1 F') :=
    ih (N - 1) (by omega) (w - 12) (by push_cast [Nat.cast_sub hN]; omega) F' hF'part
  have : qExpansion 1 F = qExpansion 1 G + c0 • qExpansion 1 E0 := by rw [hGq]; abel
  rw [this, hdec]
  exact ((Delta_ser p).mul hF's).add (Ser.smul (hF 0 (by omega)) hEs)

end OMA.S_mo_232980


namespace OMA.S_mo_232980

lemma mapGL_apply (g : SL(2, ℤ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (g i j : ℝ) := by
  simp

abbrev G0 (p : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 p).map (Matrix.SpecialLinearGroup.mapGL ℝ)

noncomputable def Wm (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  ⟨!![0, -1; (p : ℝ), 0], !![0, 1 / (p : ℝ); -1, 0], by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr 1; simp [this], by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr 1; simp [this]⟩

lemma Wm_val (p : ℕ) [NeZero p] : ((Wm p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; (p : ℝ), 0] := rfl
lemma Wm_inv_val (p : ℕ) [NeZero p] : (((Wm p)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1 / (p : ℝ); -1, 0] := rfl

lemma Wm_det (p : ℕ) [NeZero p] : (Wm p).det.val = p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Wm_val, Matrix.det_fin_two_of]; ring

lemma conj_mem (p : ℕ) [NeZero p] (y : GL (Fin 2) ℝ) (hy : y ∈ G0 p) :
    Wm p * y * (Wm p)⁻¹ ∈ G0 p ∧ (Wm p)⁻¹ * y * Wm p ∈ G0 p := by
  obtain ⟨γ, hγ, rfl⟩ := hy
  rw [SetLike.mem_coe, CongruenceSubgroup.Gamma0_mem] at hγ
  obtain ⟨c', hc'⟩ : (p : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rw [Matrix.det_fin_two] at this; exact this
  let γ' : SL(2, ℤ) := ⟨!![γ 1 1, -c'; -(p : ℤ) * γ 0 1, γ 0 0], by
    rw [Matrix.det_fin_two_of]; rw [hc'] at hdet; linarith⟩
  have hγ' : γ' ∈ CongruenceSubgroup.Gamma0 p := by
    rw [CongruenceSubgroup.Gamma0_mem]; simp [γ']
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmat : ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(γ 0 0 : ℝ), γ 0 1; (p : ℝ) * c', γ 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc']
  have hmat' : ((Matrix.SpecialLinearGroup.mapGL ℝ γ' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(γ 1 1 : ℝ), -c'; -(p : ℝ) * γ 0 1, γ 0 0] := by
    ext i j; rw [mapGL_apply]; fin_cases i <;> fin_cases j <;> simp [γ']
  constructor
  · refine ⟨γ', hγ', ?_⟩
    ext1
    rw [hmat', Units.val_mul, Units.val_mul, hmat, Wm_val, Wm_inv_val, Matrix.mul_fin_two,
      Matrix.mul_fin_two]
    congr 1 <;> simp <;> field_simp <;> simp
  · refine ⟨γ', hγ', ?_⟩
    ext1
    rw [hmat', Units.val_mul, Units.val_mul, hmat, Wm_val, Wm_inv_val, Matrix.mul_fin_two,
      Matrix.mul_fin_two]
    congr 1 <;> simp <;> field_simp <;> simp

lemma conj_eq (p : ℕ) [NeZero p] : ConjAct.toConjAct (Wm p)⁻¹ • G0 p = G0 p := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  constructor
  · intro h
    have := (conj_mem p _ h).2
    simpa [mul_assoc] using this
  · intro h; exact (conj_mem p x h).1

end OMA.S_mo_232980


namespace OMA.S_mo_232980

lemma G0_le (p : ℕ) : G0 p ≤ 𝒮ℒ := Subgroup.map_le_range _ _

instance G0_arith (p : ℕ) [NeZero p] : (G0 p).IsArithmetic := by
  have := (Subgroup.isArithmetic_iff_finiteIndex (Γ := CongruenceSubgroup.Gamma0 p)).mpr
    (CongruenceSubgroup.Gamma0_is_congruence p).finiteIndex
  exact this

lemma one_mem_G0 (p : ℕ) : (1 : ℝ) ∈ (G0 p).strictPeriods := by
  have := CongruenceSubgroup.strictPeriods_Gamma0 p
  rw [this]; exact AddSubgroup.mem_zmultiples 1

noncomputable def res (p : ℕ) {k : ℤ} (D : ModularForm 𝒮ℒ k) : ModularForm (G0 p) k where
  toFun := D
  slash_action_eq' γ hγ := D.slash_action_eq' γ (G0_le p hγ)
  holo' := D.holo'
  bdd_at_cusps' hc := D.bdd_at_cusps' (hc.mono (G0_le p))

lemma res_coe (p : ℕ) {k : ℤ} (D : ModularForm 𝒮ℒ k) : ⇑(res p D) = ⇑D := rfl

noncomputable def DeltaMF : ModularForm 𝒮ℒ 12 := ModularFormClass.modularForm CuspForm.discriminant

lemma DeltaMF_q : qExpansion 1 DeltaMF = X * mapC (CS + 100 * X * sigS 3 ^ 2 + 8000 * X ^ 2 * sigS 3 ^ 3 - 147 * X * sigS 5 ^ 2) := by
  have : ⇑DeltaMF = ⇑CuspForm.discriminant := rfl
  rw [this, CuspForm.coe_discriminant, Delta_q, DS, map_mul]
  simp [mapC]

lemma Dexists (p : ℕ) (r : ℕ) : ∃ Dr : ModularForm 𝒮ℒ (12 * r : ℕ), ∃ U : PowerSeries ℂ,
    qExpansion 1 Dr = X ^ r * U ∧ coeff 0 U = 1 ∧ Ser p U := by
  induction r with
  | zero =>
    have h1 : ⇑(1 : ModularForm 𝒮ℒ 0) = (1 : ℍ → ℂ) := by funext z; simp
    refine ⟨mcast (by simp) (1 : ModularForm 𝒮ℒ 0) rfl, 1, ?_, by simp, Ser.one p⟩
    rw [ModularForm.qExpansion_mcast, h1, qExpansion_one]; simp
  | succ r ih =>
    obtain ⟨Dr, U, hU, hU0, hUs⟩ := ih
    refine ⟨mcast (by push_cast; ring) (Dr.mul DeltaMF) rfl,
      U * mapC (CS + 100 * X * sigS 3 ^ 2 + 8000 * X ^ 2 * sigS 3 ^ 3 - 147 * X * sigS 5 ^ 2), ?_, ?_,
      hUs.mul (Ser.map _ _)⟩
    · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul (by norm_num) one_mem_SL, hU,
        DeltaMF_q]
      ring
    · rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hU0]
      simp [mapC, CS, sigS]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_mk]
      norm_num

end OMA.S_mo_232980


namespace OMA.S_mo_232980

lemma slash_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (f : ℍ → ℂ) (k : ℤ) (τ : ℍ) :
    (f ∣[k] g) τ = f (g • τ) * (((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) ^ (k - 1) * denom g τ ^ (-k) := by
  have hg' : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using hg
  rw [ModularForm.slash_def]
  simp [σ, hg', abs_of_pos hg']

lemma Wm_smul (p : ℕ) [NeZero p] (z : ℍ) : ((Wm p • z : ℍ) : ℂ) = -1 / ((p : ℂ) * z) := by
  have hdet : 0 < (Wm p).det.val := by rw [Wm_det]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [coe_smul_of_det_pos hdet]
  simp [num, denom, Wm_val]

lemma Wm_det' (p : ℕ) [NeZero p] : ((Wm p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = p := by
  rw [Wm_val, Matrix.det_fin_two_of]; ring

lemma Wm_denom (p : ℕ) [NeZero p] (z : ℍ) : denom (Wm p) z = (p : ℂ) * z := by
  simp [denom, Wm_val]

lemma IsI.zpow {p : ℕ} (hp : p ≠ 0) (m : ℤ) : IsI p ((p : ℂ) ^ m) := by
  rcases le_or_gt 0 m with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using IsI.ppow p n
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h.le
    rw [hn, zpow_neg, zpow_natCast]
    exact IsI.pinv hp n

lemma fricke_eq (p : ℕ) [NeZero p] (k : ℤ) (f : ℍ → ℂ) :
    fricke p k f = (((Real.rpow (p : ℝ) (-(k : ℝ) / 2) : ℝ) : ℂ) * p) • (f ∣[k] Wm p) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hdet : 0 < (Wm p).det.val := by rw [Wm_det]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  funext z
  rw [Pi.smul_apply, slash_pos _ hdet, Wm_denom, Wm_det', fricke, ← Wm_smul, ofComplex_apply]
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [mul_zpow, zpow_sub₀ (by simpa using hp), zpow_neg, zpow_neg]
  push_cast
  simp only [smul_eq_mul]
  field_simp

end OMA.S_mo_232980


namespace OMA.S_mo_232980

noncomputable def Dm (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  ⟨!![(p : ℝ), 0; 0, 1], !![1 / (p : ℝ), 0; 0, 1], by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr 1; simp [this], by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr 1; simp [this]⟩

lemma Dm_val (p : ℕ) [NeZero p] : ((Dm p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := rfl
lemma Dm_inv_val (p : ℕ) [NeZero p] : (((Dm p)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1 / (p : ℝ), 0; 0, 1] := rfl

lemma Dm_det_pos (p : ℕ) [NeZero p] : 0 < (Dm p).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Dm_val, Matrix.det_fin_two_of]
  have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  linarith

lemma Dm_det' (p : ℕ) [NeZero p] : ((Dm p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = p := by
  rw [Dm_val, Matrix.det_fin_two_of]; ring

lemma Dm_smul (p : ℕ) [NeZero p] (z : ℍ) : ((Dm p • z : ℍ) : ℂ) = (p : ℂ) * z := by
  rw [coe_smul_of_det_pos (Dm_det_pos p)]
  simp [num, denom, Dm_val]

lemma Dm_denom (p : ℕ) [NeZero p] (z : ℍ) : denom (Dm p) z = 1 := by
  simp [denom, Dm_val]

lemma Wm_eq (p : ℕ) [NeZero p] :
    Wm p = Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S * Dm p := by
  ext i j
  rw [Units.val_mul, Wm_val, Dm_val]
  have : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      = !![0, -1; 1, 0] := by
    ext a b; rw [mapGL_apply, ModularGroup.coe_S]; fin_cases a <;> fin_cases b <;> simp
  rw [this, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp

lemma one_mem_conjD (p : ℕ) [NeZero p] :
    (1 : ℝ) ∈ (ConjAct.toConjAct (Dm p)⁻¹ • (𝒮ℒ : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    inv_inv, ConjAct.toConjAct_smul]
  let t : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp [Matrix.det_fin_two_of]⟩
  refine ⟨t, ?_⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  ext i j
  rw [mapGL_apply, Units.val_mul, Units.val_mul, Dm_val, Dm_inv_val]
  have : ((Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := by
    simp [Matrix.GeneralLinearGroup.upperRightHom]
  rw [this, Matrix.mul_fin_two, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp [t, hp]

lemma qParam_mul (p : ℕ) (z : ℂ) :
    Function.Periodic.qParam 1 ((p : ℂ) * z) = Function.Periodic.qParam 1 z ^ p := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- q-expansion of D(p z) -/
lemma Dp_coeff (p : ℕ) [NeZero p] {w : ℤ} (D : ModularForm 𝒮ℒ w) (n : ℕ) :
    coeff n (qExpansion 1 (ModularForm.translate D (Dm p))) =
      if p ∣ n then (p : ℂ) ^ (w - 1) * coeff (n / p) (qExpansion 1 D) else 0 := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique
    (c := fun n => if p ∣ n then (p : ℂ) ^ (w - 1) * coeff (n / p) (qExpansion 1 D) else 0)
    (by norm_num) (one_mem_conjD p) ?_ n
  intro τ
  rw [ModularForm.coe_translate, slash_pos _ (Dm_det_pos p), Dm_det', Dm_denom]
  have hs := ModularForm.hasSum_qExpansion (h := 1) (f := D) (by norm_num) one_mem_SL (Dm p • τ)
  rw [Dm_smul, qParam_mul] at hs
  have hs2 := hs.mul_right ((p : ℂ) ^ (w - 1))
  simp only [one_zpow, mul_one]
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne p)) h
  rw [← hasSum_extend_zero hinj] at hs2
  have key : (fun n : ℕ => (if p ∣ n then (p : ℂ) ^ (w - 1) * coeff (n / p) (qExpansion 1 D) else 0) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ n) = Function.extend (fun m : ℕ => p * m)
      (fun i => coeff i (qExpansion 1 D) * (Function.Periodic.qParam 1 (τ : ℂ) ^ p) ^ i *
        (p : ℂ) ^ (w - 1)) 0 := by
    funext n
    by_cases hn : p ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [if_pos (dvd_mul_right p m), hinj.extend_apply]
      simp only [smul_eq_mul]
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne p)), pow_mul]
      ring
    · rw [if_neg hn, Function.extend_apply']
      · simp
      · rintro ⟨m, rfl⟩; exact hn (dvd_mul_right p m)
  rw [key]; exact hs2

end OMA.S_mo_232980

namespace OMA.S_mo_232980

noncomputable def Hf (p : ℕ) [NeZero p] {w : ℤ} (F : ModularForm (G0 p) w) : ModularForm (G0 p) w where
  toFun := ⇑F ∣[w] Wm p
  slash_action_eq' γ hγ := (ModularForm.translate F (Wm p)).slash_action_eq' γ (by rw [conj_eq]; exact hγ)
  holo' := (ModularForm.translate F (Wm p)).holo'
  bdd_at_cusps' hc := (ModularForm.translate F (Wm p)).bdd_at_cusps' (by rw [conj_eq]; exact hc)

lemma Hf_coe (p : ℕ) [NeZero p] {w : ℤ} (F : ModularForm (G0 p) w) : ⇑(Hf p F) = ⇑F ∣[w] Wm p := rfl

lemma memG0 (p : ℕ) (γ : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ G0 p ↔ γ ∈ CongruenceSubgroup.Gamma0 p := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    rwa [Matrix.SpecialLinearGroup.mapGL_injective h] at hδ
  · intro h; exact ⟨γ, h, rfl⟩

def Mi (j : ℤ) : SL(2, ℤ) := ⟨!![j, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩
def Mj (j : ℤ) : SL(2, ℤ) := ⟨!![0, -1; 1, j], by simp [Matrix.det_fin_two_of]⟩

lemma Mj_Mi (j : ℤ) : Mj j * Mi j = 1 := by
  ext a b
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases a <;> fin_cases b <;> simp [Mi, Mj, Matrix.mul_apply, Fin.sum_univ_two]

lemma inv_mul_10 (α β : SL(2, ℤ)) : (α⁻¹ * β) 1 0 = α 0 0 * β 1 0 - α 1 0 * β 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

abbrev SLs : Subgroup (GL (Fin 2) ℝ) := 𝒮ℒ

def toSL (γ : SL(2, ℤ)) : (SLs) := ⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩

lemma quot_eq (p : ℕ) (α β : SL(2, ℤ)) :
    ((toSL α : SLs) : SLs ⧸ (G0 p).subgroupOf SLs) = (toSL β : SLs) ↔
      α⁻¹ * β ∈ CongruenceSubgroup.Gamma0 p := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, ← memG0]
  simp [toSL]

noncomputable def cosetMap (p : ℕ) : Option (Fin p) → SLs ⧸ (G0 p).subgroupOf SLs
  | none => ((toSL 1 : SLs) : SLs ⧸ (G0 p).subgroupOf SLs)
  | some j => ((toSL (Mi j) : SLs) : SLs ⧸ (G0 p).subgroupOf SLs)

lemma cosetMap_bij (p : ℕ) (hp : p.Prime) : Function.Bijective (cosetMap p) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro (_ | i) (_ | j) h
    · rfl
    · exfalso
      simp only [cosetMap] at h
      rw [quot_eq, CongruenceSubgroup.Gamma0_mem, inv_mul_10] at h
      simp [Mi] at h
    · exfalso
      simp only [cosetMap] at h
      rw [quot_eq, CongruenceSubgroup.Gamma0_mem, inv_mul_10] at h
      simp [Mi] at h
    · simp only [cosetMap] at h
      rw [quot_eq, CongruenceSubgroup.Gamma0_mem, inv_mul_10] at h
      simp [Mi] at h
      have h' : ((i : ℕ) : ZMod p) = ((j : ℕ) : ZMod p) := by
        push_cast at h ⊢; linear_combination -h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h'
      rw [Fin.ext h']
  · intro q
    induction q using QuotientGroup.induction_on with
    | H h =>
    obtain ⟨x, ⟨γ, rfl⟩⟩ := h
    show ∃ a, cosetMap p a = ((toSL γ : SLs) : SLs ⧸ (G0 p).subgroupOf SLs)
    by_cases hc : ((γ 1 0 : ℤ) : ZMod p) = 0
    · refine ⟨none, ?_⟩
      show ((toSL 1 : SLs) : SLs ⧸ (G0 p).subgroupOf SLs) = (toSL γ : SLs)
      rw [quot_eq, CongruenceSubgroup.Gamma0_mem, inv_mul_10]
      simpa using hc
    · set j : ZMod p := (-((γ 0 0 : ℤ) : ZMod p)) * ((γ 1 0 : ℤ) : ZMod p)⁻¹ with hj
      refine ⟨some ⟨j.val, ZMod.val_lt j⟩, ?_⟩
      show ((toSL (Mi _) : SLs) : SLs ⧸ (G0 p).subgroupOf SLs) = (toSL γ : SLs)
      rw [quot_eq, CongruenceSubgroup.Gamma0_mem, inv_mul_10]
      simp only [Mi]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      rw [ZMod.natCast_zmod_val, hj]
      field_simp
      ring

end OMA.S_mo_232980


namespace OMA.S_mo_232980

lemma mapGL_Mj (j : ℤ) : Matrix.SpecialLinearGroup.mapGL ℝ (Mj j) =
    (Matrix.SpecialLinearGroup.mapGL ℝ (Mi j))⁻¹ := by
  rw [_root_.eq_inv_iff_mul_eq_one, ← map_mul, Mj_Mi, map_one]

lemma trace_eq (p : ℕ) (hp : p.Prime) [NeZero p] {w : ℤ} (F : ModularForm (G0 p) w) :
    ⇑(ModularForm.trace 𝒮ℒ F) = ⇑F + ∑ j : Fin p, ⇑F ∣[w] Matrix.SpecialLinearGroup.mapGL ℝ (Mj j) := by
  let : Fintype (SLs ⧸ (G0 p).subgroupOf SLs) := Fintype.ofFinite _
  have h1 : ⇑(ModularForm.trace 𝒮ℒ F) = ∑ q : SLs ⧸ (G0 p).subgroupOf SLs, SlashInvariantForm.quotientFunc F q := rfl
  rw [h1, ← (cosetMap_bij p hp).sum_comp, Fintype.sum_option]
  congr 1
  · show SlashInvariantForm.quotientFunc F ⟦toSL 1⟧ = _
    rw [SlashInvariantForm.quotientFunc_mk]
    simp [toSL]
  · refine Finset.sum_congr rfl fun j _ => ?_
    show SlashInvariantForm.quotientFunc F ⟦toSL (Mi j)⟧ = _
    rw [SlashInvariantForm.quotientFunc_mk, mapGL_Mj]
    rfl

end OMA.S_mo_232980

namespace OMA.S_mo_232980

noncomputable def Am (p : ℕ) [NeZero p] (j : ℤ) : GL (Fin 2) ℝ := Wm p * Matrix.SpecialLinearGroup.mapGL ℝ (Mj j)

lemma Am_val (p : ℕ) [NeZero p] (j : ℤ) :
    ((Am p j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, -(j : ℝ); 0, -(p : ℝ)] := by
  have hM : ((Matrix.SpecialLinearGroup.mapGL ℝ (Mj j) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -1; 1, (j : ℝ)] := by
    ext a b; rw [mapGL_apply]; fin_cases a <;> fin_cases b <;> simp [Mj]
  rw [Am, Units.val_mul, Wm_val, hM, Matrix.mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

lemma Am_det (p : ℕ) [NeZero p] (j : ℤ) : ((Am p j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = p := by
  rw [Am_val, Matrix.det_fin_two_of]; ring

lemma Am_det_pos (p : ℕ) [NeZero p] (j : ℤ) : 0 < (Am p j).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Am_det]
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)

lemma Am_smul (p : ℕ) [NeZero p] (j : ℤ) (z : ℍ) : ((Am p j • z : ℍ) : ℂ) = ((z : ℂ) + j) / p := by
  rw [coe_smul_of_det_pos (Am_det_pos p j)]
  simp [num, denom, Am_val]
  have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp
  ring

lemma Am_denom (p : ℕ) [NeZero p] (j : ℤ) (z : ℍ) : denom (Am p j) z = -(p : ℂ) := by
  simp [denom, Am_val]

lemma slash_Am (p : ℕ) [NeZero p] {w : ℤ} (F : ℍ → ℂ) (j : ℤ) (τ : ℍ) :
    ((F ∣[w] Wm p) ∣[w] Matrix.SpecialLinearGroup.mapGL ℝ (Mj j)) τ =
      ((p : ℂ) ^ (w - 1) * (-(p : ℂ)) ^ (-w)) * F (Am p j • τ) := by
  rw [← SlashAction.slash_mul, ← Am, slash_pos _ (Am_det_pos p j), Am_det, Am_denom]
  push_cast; ring

lemma rou_sum (p : ℕ) (hp : p.Prime) (m : ℕ) :
    ∑ j ∈ Finset.range p, (Complex.exp (2 * Real.pi * Complex.I / p) ^ m) ^ j =
      if p ∣ m then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).mpr h]; simp
  · have hc : m.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
    exact (hζ.pow_of_coprime m hc).geom_sum_eq_zero hp.one_lt

lemma qParam_Am (p : ℕ) [NeZero p] (j : ℕ) (τ : ℍ) (m : ℕ) :
    Function.Periodic.qParam 1 ((Am p j • τ : ℍ) : ℂ) ^ m =
      Complex.exp (2 * Real.pi * Complex.I * τ / p) ^ m *
        (Complex.exp (2 * Real.pi * Complex.I / p) ^ m) ^ j := by
  rw [Am_smul]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

end OMA.S_mo_232980

namespace OMA.S_mo_232980

lemma qParam_e (p : ℕ) [NeZero p] (τ : ℍ) :
    Function.Periodic.qParam 1 (τ : ℂ) = Complex.exp (2 * Real.pi * Complex.I * τ / p) ^ p := by
  have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; field_simp; simp

lemma Up_hasSum (p : ℕ) (hp : p.Prime) [NeZero p] {w : ℤ} (F : ModularForm (G0 p) w) (τ : ℍ) :
    HasSum (fun n : ℕ => ((p : ℂ) * coeff (p * n) (qExpansion 1 F)) • Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (∑ j : Fin p, F (Am p ((j : ℕ) : ℤ) • τ)) := by
  have hs : ∀ j ∈ (Finset.univ : Finset (Fin p)), HasSum
      (fun m => coeff m (qExpansion 1 F) * Function.Periodic.qParam 1 ((Am p ((j : ℕ) : ℤ) • τ : ℍ) : ℂ) ^ m)
      (F (Am p ((j : ℕ) : ℤ) • τ)) :=
    fun j _ => ModularForm.hasSum_qExpansion (h := 1) (f := F) (by norm_num) (one_mem_G0 p) _
  have h2 := hasSum_sum hs
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne p)) h
  rw [← hasSum_extend_zero hinj]
  convert h2 using 1
  funext m
  simp only [qParam_Am]
  set e := Complex.exp (2 * Real.pi * Complex.I * τ / p)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hsum : (∑ j : Fin p, coeff m (qExpansion 1 F) * (e ^ m * (ζ ^ m) ^ (j : ℕ))) =
      coeff m (qExpansion 1 F) * e ^ m * (if p ∣ m then (p : ℂ) else 0) := by
    rw [← rou_sum p hp m, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun j => coeff m (qExpansion 1 F) * e ^ m * (ζ ^ m) ^ j)]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, qParam_e p τ]
  by_cases hn : p ∣ m
  · obtain ⟨n, rfl⟩ := hn
    rw [if_pos (dvd_mul_right p n), hinj.extend_apply]
    simp only [smul_eq_mul]
    rw [← pow_mul]; ring
  · rw [if_neg hn, Function.extend_apply']
    · simp
    · rintro ⟨n, rfl⟩; exact hn (dvd_mul_right p n)

end OMA.S_mo_232980

namespace OMA.S_mo_232980

lemma trace_coeff (p : ℕ) (hp : p.Prime) [NeZero p] {w : ℤ} (F : ModularForm (G0 p) w) (n : ℕ) :
    coeff n (qExpansion 1 (ModularForm.trace 𝒮ℒ (Hf p F))) =
      coeff n (qExpansion 1 (Hf p F)) +
        ((p : ℂ) ^ (w - 1) * (-(p : ℂ)) ^ (-w)) * ((p : ℂ) * coeff (p * n) (qExpansion 1 F)) := by
  set T := ModularForm.trace 𝒮ℒ (Hf p F)
  set Dif : ModularForm (G0 p) w := res p T - Hf p F
  have hfun : ∀ τ, Dif τ = ((p : ℂ) ^ (w - 1) * (-(p : ℂ)) ^ (-w)) * ∑ j : Fin p, F (Am p ((j : ℕ) : ℤ) • τ) := by
    intro τ
    have : Dif τ = T τ - Hf p F τ := rfl
    rw [this, trace_eq p hp, Pi.add_apply, add_sub_cancel_left, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Hf_coe, slash_Am]
  have hc := ModularFormClass.qExpansion_coeff_unique
    (c := fun n => ((p : ℂ) ^ (w - 1) * (-(p : ℂ)) ^ (-w)) * ((p : ℂ) * coeff (p * n) (qExpansion 1 F)))
    (f := Dif) (by norm_num) (one_mem_G0 p) (fun τ => by
      rw [hfun]
      have := (Up_hasSum p hp F τ).mul_left ((p : ℂ) ^ (w - 1) * (-(p : ℂ)) ^ (-w))
      simpa only [smul_eq_mul, mul_assoc] using this) n
  have hsub : qExpansion 1 Dif = qExpansion 1 T - qExpansion 1 (Hf p F) := by
    have : ⇑Dif = ⇑(res p T) - ⇑(Hf p F) := rfl
    rw [this, ModularForm.qExpansion_sub (by norm_num) (one_mem_G0 p), res_coe]
  rw [hsub, map_sub] at hc
  linear_combination -hc

lemma odd_zero (p : ℕ) [NeZero p] {k : ℤ} (hk : Odd k) (f : ModularForm (G0 p) k) : ⇑f = 0 := by
  have hmem : Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ)) ∈ G0 p := by
    rw [memG0, CongruenceSubgroup.Gamma0_mem]; simp
  have h := f.slash_action_eq' _ hmem
  funext τ
  have h2 := congrFun h τ
  have hm : ((Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
    ext a b; rw [mapGL_apply]; fin_cases a <;> fin_cases b <;> simp
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ))).det.val := by
    rw [Matrix.SpecialLinearGroup.det_mapGL]; norm_num
  rw [slash_pos _ hdet] at h2
  have hs : Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ)) • τ = τ := by
    ext1
    rw [coe_smul_of_det_pos hdet]
    simp [num, denom, hm]
  rw [hs] at h2
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ))) τ = -1 := by
    simp [denom, hm]
  rw [hd, hm] at h2
  simp only [Matrix.det_neg, Fintype.card_fin, Matrix.det_one] at h2
  rw [zpow_neg, Odd.neg_one_zpow hk] at h2
  norm_num at h2
  simp only [Pi.zero_apply]
  linear_combination -h2 / 2

lemma Dp_coe (p : ℕ) [NeZero p] {v : ℤ} (D : ModularForm 𝒮ℒ v) :
    ⇑(Hf p (res p D)) = ⇑(ModularForm.translate D (Dm p)) := by
  rw [Hf_coe, res_coe, ModularForm.coe_translate, Wm_eq, SlashAction.slash_mul]
  exact congrArg (· ∣[v] Dm p) (D.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩)

lemma mul_Hf (p : ℕ) [NeZero p] {k v : ℤ} (f : ModularForm (G0 p) k) (g : ModularForm (G0 p) v) :
    ⇑(Hf p (f.mul g)) = (p : ℂ) • (⇑(Hf p f) * ⇑(Hf p g)) := by
  rw [Hf_coe, Hf_coe, Hf_coe, ModularForm.coe_mul, ModularForm.mul_slash]
  have : |((Wm p).det : ℝ)| = (p : ℝ) := by
    rw [Wm_det]; exact abs_of_nonneg (Nat.cast_nonneg p)
  rw [this]
  funext τ
  simp

lemma IsI.kappa {p : ℕ} (hp : p ≠ 0) (w : ℤ) : IsI p ((p : ℂ) ^ (w - 1) * (-(p : ℂ)) ^ (-w)) := by
  refine (IsI.zpow hp _).mul ?_
  rw [neg_eq_neg_one_mul, mul_zpow]
  refine IsI.mul ?_ (IsI.zpow hp _)
  rcases Int.even_or_odd (-w) with h | h
  · rw [Even.neg_one_zpow h]; simpa using IsI.int p 1
  · rw [Odd.neg_one_zpow h]; simpa using IsI.int p (-1)

end OMA.S_mo_232980

namespace OMA.S_mo_232980

lemma IsI.pinvz {p : ℕ} (hp : p ≠ 0) (m : ℤ) : IsI p (((p : ℂ) ^ m)⁻¹) := by
  rw [← zpow_neg]; exact IsI.zpow hp _

lemma Ser.Xpow (p r : ℕ) : Ser p ((X : PowerSeries ℂ) ^ r) := by
  have := Ser.map p (X ^ r)
  rwa [map_pow, PowerSeries.map_X] at this

lemma key (p : ℕ) (hp : p.Prime) [NeZero p] (k : ℤ) (f : ModularForm (G0 p) k)
    (hf : Ser p (qExpansion 1 f)) : Ser p (qExpansion 1 (Hf p f)) := by
  have hp0 := hp.ne_zero
  have hppos : 0 < p := Nat.pos_of_ne_zero hp0
  have hp2 := hp.two_le
  set r := k.toNat + 1 with hr
  obtain ⟨Dr, U, hU, hU0, hUs⟩ := Dexists p r
  set D' := Hf p (res p Dr) with hD'
  set Fm := f.mul (res p Dr) with hFmdef
  set T := ModularForm.trace 𝒮ℒ (Hf p Fm) with hTdef
  have hXU : Ser p (X ^ r * U) := (Ser.Xpow p r).mul hUs
  have hDr : Ser p (qExpansion 1 Dr) := hU ▸ hXU
  have hFm : Ser p (qExpansion 1 Fm) := by
    rw [hFmdef, ModularForm.qExpansion_mul (by norm_num) (one_mem_G0 p)]
    exact hf.mul (by rw [res_coe]; exact hDr)
  set a : ℤ := ((12 * r : ℕ) : ℤ) - 1 with ha
  have hD'coeff : ∀ n, coeff n (qExpansion 1 D') =
      if p ∣ n then (p : ℂ) ^ a * coeff (n / p) (X ^ r * U) else 0 := by
    intro n
    rw [show qExpansion 1 ⇑D' = qExpansion 1 ⇑(ModularForm.translate Dr (Dm p)) by rw [hD', Dp_coe],
      Dp_coeff, hU]
  have hD'0 : ∀ n < p * r, coeff n (qExpansion 1 D') = 0 := by
    intro n hn
    rw [hD'coeff]
    split_ifs with h
    · obtain ⟨q, rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ hppos, coeff_X_pow_mul']
      have : ¬ r ≤ q := by
        intro hq; have := Nat.mul_le_mul_left p hq; omega
      simp [this]
    · rfl
  have hHFm : qExpansion 1 (Hf p Fm) = (p : ℂ) • (qExpansion 1 (Hf p f) * qExpansion 1 D') := by
    rw [hFmdef, mul_Hf, ← ModularForm.coe_mul, ModularForm.qExpansion_smul (by norm_num) (one_mem_G0 p),
      ModularForm.qExpansion_mul (by norm_num) (one_mem_G0 p)]
  have hlow : ∀ n < p * r, coeff n (qExpansion 1 (Hf p Fm)) = 0 := by
    intro n hn
    rw [hHFm, PowerSeries.coeff_smul, coeff_mul]
    rw [Finset.sum_eq_zero, smul_zero]
    intro x hx
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hD'0 x.2 (by omega), mul_zero]
  have hpI : IsI p (p : ℂ) := by simpa using IsI.ppow p 1
  have hT : Ser p (qExpansion 1 T) := by
    apply L1 p (p * r - 1) _ ?_ T
    · intro n hn
      rw [hTdef, trace_coeff p hp, hlow n (by have : 1 ≤ p * r := Nat.mul_pos hppos (by omega); omega),
        zero_add]
      exact (IsI.kappa hp0 _).mul (hpI.mul (hFm _))
    · have h1 : 2 * r ≤ p * r := Nat.mul_le_mul_right r hp2
      have h2 : 1 ≤ p * r := by omega
      have h3 : ((p * r - 1 : ℕ) : ℤ) = (p * r : ℕ) - 1 := by push_cast [Nat.cast_sub h2]; ring
      rw [h3]
      have h4 : (2 * r : ℤ) ≤ ((p * r : ℕ) : ℤ) := by exact_mod_cast h1
      have h5 : (r : ℤ) = k.toNat + 1 := by rw [hr]; push_cast; ring
      have h6 : k ≤ (k.toNat : ℤ) := Int.self_le_toNat k
      push_cast
      push_cast at h4
      omega
  have hHFmS : Ser p (qExpansion 1 (Hf p Fm)) := by
    intro n
    have := trace_coeff p hp Fm n
    have e : coeff n (qExpansion 1 (Hf p Fm)) = coeff n (qExpansion 1 T) -
        ((p : ℂ) ^ (k + ((12 * r : ℕ) : ℤ) - 1) * (-(p : ℂ)) ^ (-(k + ((12 * r : ℕ) : ℤ)))) *
          ((p : ℂ) * coeff (p * n) (qExpansion 1 Fm)) := by
      rw [hTdef, this]; ring
    rw [e]
    exact (hT n).sub ((IsI.kappa hp0 _).mul (hpI.mul (hFm _)))
  set V := ((p : ℂ) ^ a)⁻¹ • qExpansion 1 D' with hV
  have hpa : (p : ℂ) ^ a ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp0)
  apply div_full (qExpansion 1 (Hf p f)) V (p * r)
  · intro j hj
    rw [hV, PowerSeries.coeff_smul, hD'0 j hj, smul_zero]
  · rw [hV, PowerSeries.coeff_smul, hD'coeff, if_pos (dvd_mul_right p r),
      Nat.mul_div_cancel_left _ hppos, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hU0, smul_eq_mul]
    field_simp
  · intro n
    rw [hV, PowerSeries.coeff_smul, hD'coeff, smul_eq_mul]
    split_ifs
    · exact (IsI.pinvz hp0 a).mul ((IsI.zpow hp0 a).mul (hXU _))
    · simpa using IsI.zero p
  · have : qExpansion 1 (Hf p f) * V = ((p : ℂ) ^ a)⁻¹ • (p : ℂ)⁻¹ • qExpansion 1 (Hf p Fm) := by
      rw [hHFm, hV, smul_smul (p : ℂ)⁻¹, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp0), one_smul,
        mul_smul_comm]
    rw [this]
    exact Ser.smul (IsI.pinvz hp0 a) (Ser.smul (by simpa using IsI.pinvz hp0 1) hHFmS)

end OMA.S_mo_232980

namespace OMA.S_mo_232980

lemma frickeIntegral (p : ℕ) (hp : p.Prime) (k : ℤ) (f : ModularForm (G0 p) k)
    (hf : hasIntegralExpansionAwayFrom p f) : hasIntegralExpansionAwayFrom p (fricke p k f) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 := hp.ne_zero
  rcases Int.even_or_odd k with hk | hk
  swap
  · have h0 := odd_zero p hk f
    have : fricke p k f = 0 := by funext z; simp [fricke, h0]
    intro n; rw [this, qExpansion_zero]; exact ⟨0, 0, by simp⟩
  have hS := key p hp k f hf
  obtain ⟨m, rfl⟩ := hk
  have hrp : Real.rpow (p : ℝ) (-((m + m : ℤ) : ℝ) / 2) = (p : ℝ) ^ (-m) := by
    rw [show (-((m + m : ℤ) : ℝ) / 2) = ((-m : ℤ) : ℝ) by push_cast; ring]
    exact Real.rpow_intCast _ _
  have hc : IsI p ((((Real.rpow (p : ℝ) (-((m + m : ℤ) : ℝ) / 2) : ℝ) : ℂ) * p)) := by
    rw [hrp]; push_cast
    exact (IsI.zpow hp0 _).mul (by simpa using IsI.ppow p 1)
  intro n
  show IsI p _
  rw [fricke_eq, ← Hf_coe, ModularForm.qExpansion_smul (by norm_num) (one_mem_G0 p),
    PowerSeries.coeff_smul, smul_eq_mul]
  exact hc.mul (hS n)

end OMA.S_mo_232980

theorem OMA.solution : type_of% @OMA.S_mo_232980.main := by
  intro p hp k f hf
  exact OMA.S_mo_232980.frickeIntegral p hp k f hf
