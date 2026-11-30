import OMAStatements.S_mo_244746

namespace CriticalInterpolation

open Polynomial Set MeasureTheory Topology BigOperators

lemma index_mono {n : ℕ} {x : ℕ → ℝ} (hx : ∀ i < n, x i < x (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) : x i ≤ x j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hx j (by omega)).le

lemma strict_index_mono {n : ℕ} {x : ℕ → ℝ} (hx : ∀ i < n, x i < x (i + 1))
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) : x i < x j :=
  (hx i (hij.trans_le hjn)).trans_le (index_mono hx (Nat.succ_le_of_lt hij) hjn)

lemma base_polynomial (n : ℕ) (x s : ℕ → ℝ) (hn : 0 < n)
    (hx : ∀ i < n, x i < x (i + 1)) (hs : ∀ i < n, s i = 1 ∨ s i = -1) :
    ∃ q : Polynomial ℝ, (∀ t, q.eval t = 0 ↔ ∃ i ≤ n, t = x i) ∧
      (∀ i < n, ∀ t ∈ Ioo (x i) (x (i + 1)), 0 < s i * q.eval t) ∧
      ∀ t > x n, 0 < s (n - 1) * q.eval t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hzero : n = 0
    · subst n
      let q := C (s 0) * (X - C (x 0)) ^ 2 * (X - C (x 1)) ^ 2
      obtain h | h := hs 0 (by omega)
      all_goals
        have hs0 : s 0 ≠ 0 := by simp [h]
        have hsign : s 0 * s 0 = 1 := by norm_num [h]
        have evalq (t : ℝ) : q.eval t = s 0 * (t - x 0)^2 * (t - x 1)^2 := by simp [q]
        refine ⟨q, ?_, ?_, ?_⟩
        · intro t
          rw [evalq]
          simp only [mul_eq_zero, hs0, false_or, sq_eq_zero_iff, sub_eq_zero]
          constructor
          · rintro (h0 | h1)
            · exact ⟨0, by omega, h0⟩
            · exact ⟨1, by omega, h1⟩
          · rintro ⟨i, hi, ht⟩
            have he : i = 0 ∨ i = 1 := by omega
            rcases he with rfl | rfl
            · exact Or.inl ht
            · exact Or.inr ht
        · intro i hi t ht
          have hi0 : i = 0 := by omega
          subst i
          rw [evalq, ← mul_assoc, ← mul_assoc, hsign, one_mul]
          exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.1.ne'))
            (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne))
        · intro t ht
          change 0 < s 0 * q.eval t
          rw [evalq, ← mul_assoc, ← mul_assoc, hsign, one_mul]
          exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ((hx 0 (by omega)).trans ht).ne'))
            (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne'))
    · have hn' : 0 < n := Nat.pos_of_ne_zero hzero
      obtain ⟨q, hqroot, hqsign, hqright⟩ :=
        ih hn' (fun i hi => hx i (by omega)) (fun i hi => hs i (by omega))
      let f : Polynomial ℝ := if s n = s (n - 1) then 1 else C (x n) - X
      let p := q * f * (X - C (x (n + 1)))^2
      have heval (t : ℝ) : p.eval t = q.eval t * f.eval t * (t - x (n + 1))^2 := by
        simp [p]
      have hflip (h : s n ≠ s (n - 1)) : s n = -s (n - 1) := by
        rcases hs n (by omega) with h₁ | h₁ <;>
          rcases hs (n - 1) (by omega) with h₂ | h₂ <;> simp_all
      have hr (t : ℝ) (ht : x n < t) :
          0 < s n * (q.eval t * f.eval t) := by
        by_cases he : s n = s (n - 1)
        · simpa [f, he] using hqright t ht
        · have h := mul_pos (hqright t ht) (sub_pos.mpr ht)
          simp only [f, if_neg he, eval_sub, eval_C, eval_X, hflip he]
          calc
            0 < (s (n - 1) * q.eval t) * (t - x n) := h
            _ = -s (n - 1) * (q.eval t * (x n - t)) := by ring
      refine ⟨p, ?_, ?_, ?_⟩
      · intro t
        rw [heval]
        simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, hqroot]
        constructor
        · rintro ((⟨i, hi, ht⟩ | hf) | ht)
          · exact ⟨i, by omega, ht⟩
          · by_cases he : s n = s (n - 1)
            · simp [f, he] at hf
            · have hf' : x n - t = 0 := by simpa [f, he] using hf
              exact ⟨n, by omega, (sub_eq_zero.mp hf').symm⟩
          · exact ⟨n + 1, le_rfl, ht⟩
        · rintro ⟨i, hi, ht⟩
          rcases lt_or_eq_of_le hi with hlt | rfl
          · exact Or.inl (Or.inl ⟨i, by omega, ht⟩)
          · exact Or.inr ht
      · intro i hi t ht
        have hb : t < x (n + 1) := ht.2.trans_le (index_mono hx (by omega) le_rfl)
        rw [heval, ← mul_assoc]
        apply mul_pos _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hb.ne))
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · rw [← mul_assoc]
          apply mul_pos (hqsign i hlt t ht)
          have hb' : t < x n := ht.2.trans_le (index_mono hx (by omega) (by omega))
          by_cases he : s n = s (n - 1)
          · simp [f, he]
          · simpa [f, he] using sub_pos.mpr hb'
        · exact hr t ht.1
      · intro t ht
        change 0 < s n * p.eval t
        rw [heval, ← mul_assoc]
        exact mul_pos (hr t ((hx n (by omega)).trans ht))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne'))

lemma dense_exact_fiber {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Submodule ℝ E) (hd : Dense (S : Set E)) (T : E →L[ℝ] F)
    (hT : Function.Surjective T) (g : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ S, T v = T g ∧ ‖v - g‖ < ε := by
  have hST : (T.domRestrict S).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨x, rfl⟩ := hT y
    have hz : T x ∈ closure (T '' (S : Set E)) :=
      image_closure_subset_closure_image T.continuous ⟨x, hd x, rfl⟩
    have hc : IsClosed (T '' (S : Set E)) :=
      (S.map T.toLinearMap).closed_of_finiteDimensional
    rw [hc.closure_eq] at hz
    obtain ⟨z, hz, he⟩ := hz
    exact ⟨⟨z, hz⟩, he⟩
  obtain ⟨R, hR⟩ := (T.domRestrict S).exists_rightInverse_of_surjective hST
  let Correct (v : E) : E := v + (R (T g - T v)).val
  have hc : Continuous Correct := by
    unfold Correct
    fun_prop
  have hg : Correct g = g := by simp [Correct]
  have hOpen : IsOpen (Correct ⁻¹' Metric.ball g ε) := Metric.isOpen_ball.preimage hc
  have hne : (Correct ⁻¹' Metric.ball g ε).Nonempty := ⟨g, by simpa [hg] using
    (Metric.mem_ball_self hε : g ∈ Metric.ball g ε)⟩
  obtain ⟨v, hv, hv'⟩ := hd.exists_mem_open hOpen hne
  refine ⟨Correct v, S.add_mem hv (R _).2, ?_, ?_⟩
  · have he := congrArg (fun L : F →L[ℝ] F => L (T g - T v)) hR
    change T ((R (T g - T v)).val) = T g - T v at he
    simp only [Correct, map_add, he, add_sub_cancel]
  · simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hv'

noncomputable def momentAt {a b : ℝ} (hab : a ≤ b) {l r : ℝ} (hlr : l ≤ r)
    (w : ℝ → ℝ) (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t) : C(Icc a b, ℝ) →L[ℝ] ℝ :=
  let L : C(Icc a b, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ t in l..r, w t * g (projIcc a b hab t)
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, mul_add]
        apply intervalIntegral.integral_add <;> exact
          (hw.mul (ContinuousMap.continuous _ |>.comp continuous_projIcc)).intervalIntegrable _ _
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (w _), intervalIntegral.integral_const_mul] }
  L.mkContinuous (∫ t in l..r, w t) fun g => by
    have hg : Continuous (fun t => g (projIcc a b hab t)) :=
      g.continuous.comp continuous_projIcc
    change |∫ t in l..r, w t * g (projIcc a b hab t)| ≤ _
    calc
      _ ≤ ∫ t in l..r, |w t * g (projIcc a b hab t)| :=
        intervalIntegral.abs_integral_le_integral_abs hlr
      _ ≤ ∫ t in l..r, w t * ‖g‖ := by
        apply intervalIntegral.integral_mono_on hlr ((hw.mul hg).abs.intervalIntegrable _ _)
          ((hw.mul continuous_const).intervalIntegrable _ _)
        intro t _
        change |w t * g (projIcc a b hab t)| ≤ w t * ‖g‖
        rw [abs_mul, abs_of_nonneg (hw₀ t)]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (hw₀ t)
      _ = _ := intervalIntegral.integral_mul_const _ _

noncomputable def bump (l r : ℝ) (t : ℝ) : ℝ := max 0 ((t - l) * (r - t))

lemma bump_continuous (l r : ℝ) : Continuous (bump l r) := by
  unfold bump
  fun_prop

lemma bump_pos {l r t : ℝ} (h : t ∈ Ioo l r) : 0 < bump l r t :=
  (mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)).trans_le (le_max_right _ _)

lemma bump_zero {l r t : ℝ} (hlr : l ≤ r) (h : t ≤ l ∨ r ≤ t) : bump l r t = 0 := by
  apply max_eq_left
  rcases h with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (h.trans hlr))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlr.trans h)) (sub_nonpos.mpr h)

lemma positive_moment_polynomial {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ)
    (hx : ∀ i < n, x i < x (i + 1))
    (w : ℝ → ℝ) (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t)
    (hwpos : ∀ i < n, ∀ t ∈ Ioo (x i) (x (i + 1)), 0 < w t)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ p : Polynomial ℝ, (∀ t ∈ Icc (x 0) (x n), 0 < p.eval t) ∧
      ∀ i : Fin n, (∫ t in x i..x (i + 1), w t * p.eval t) = v i := by
  classical
  let a := x 0
  let b := x n
  have hab : a ≤ b := index_mono hx (Nat.zero_le _) le_rfl
  let J := Set.Icc a b
  have hrange (i : Fin n) :
      Icc (x i) (x (i + 1)) ⊆ J :=
    Icc_subset_Icc (index_mono hx (Nat.zero_le _) i.isLt.le)
      (index_mono hx (Nat.succ_le_of_lt i.isLt) le_rfl)
  let T : C(J, ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i =>
    momentAt hab (hx i i.isLt).le w hw hw₀
  have hT (g : C(J, ℝ)) (i : Fin n) :
      T g i = ∫ t in x i..x (i + 1), w t * g (projIcc a b hab t) := rfl
  let B (i : Fin n) : C(J, ℝ) :=
    ⟨fun z => bump (x i) (x (i + 1)) z.val, (bump_continuous _ _).comp continuous_subtype_val⟩
  let m (i : Fin n) : ℝ := ∫ t in x i..x (i + 1), w t * bump (x i) (x (i + 1)) t
  have hm (i : Fin n) : 0 < m i :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hw.mul (bump_continuous _ _)).intervalIntegrable _ _)
      (fun t ht => mul_pos (hwpos i i.isLt t ht) (bump_pos ht)) (hx i i.isLt)
  have hB (i j : Fin n) : T (B i) j = if i = j then m i else 0 := by
    rw [hT]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      unfold m
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (hx i i.isLt).le]
      intro t ht
      simp [B, projIcc_of_mem hab (hrange i ht)]
    · rw [if_neg h, ← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (hx j j.isLt).le]
      intro t ht
      have hz : bump (x i) (x (i + 1)) t = 0 := by
        apply bump_zero (hx i i.isLt).le
        rcases lt_or_gt_of_ne h with hij | hji
        · right
          exact (index_mono hx (Nat.succ_le_of_lt hij) j.isLt.le).trans ht.1
        · left
          exact ht.2.trans (index_mono hx (Nat.succ_le_of_lt hji) i.isLt.le)
      simp [B, projIcc_of_mem hab (hrange j ht), hz]
  have hsum (c : Fin n → ℝ) (j : Fin n) :
      T (∑ i, c i • B i) j = c j * m j := by
    simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB, mul_ite]
  have hsurj : Function.Surjective T := by
    intro u
    refine ⟨∑ i, (u i / m i) • B i, funext fun j => ?_⟩
    rw [hsum]
    exact div_mul_cancel₀ _ (hm j).ne'
  let mass (i : Fin n) : ℝ := ∫ t in x i..x (i + 1), w t
  have hmass (i : Fin n) : 0 ≤ mass i :=
    intervalIntegral.integral_nonneg (hx i i.isLt).le (fun t _ => hw₀ t)
  let ratio (i : Fin n) := v i / (mass i + 1)
  have hratio (i : Fin n) : 0 < ratio i :=
    div_pos (hv i) (by linarith [hmass i])
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let ε := (Finset.univ.inf' hne ratio) / 2
  have hmin : 0 < Finset.univ.inf' hne ratio :=
    (Finset.lt_inf'_iff hne).mpr fun i _ => hratio i
  have hε : 0 < ε := div_pos hmin (by norm_num)
  have hεlt (i : Fin n) : ε < ratio i :=
    (half_lt_self hmin).trans_le (Finset.inf'_le ratio (Finset.mem_univ i))
  let c (i : Fin n) : ℝ := (v i - ε * mass i) / m i
  have hc (i : Fin n) : 0 ≤ c i := by
    have hi : ε * (mass i + 1) < v i :=
      (lt_div_iff₀ (by linarith [hmass i])).mp (hεlt i)
    exact div_nonneg (by linarith) (hm i).le
  let g : C(J, ℝ) := ContinuousMap.const _ ε + ∑ i, c i • B i
  have hg (t : J) : ε ≤ g t := by
    change ε ≤ ε + (∑ i, c i • B i) t
    rw [ContinuousMap.sum_apply]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (hc i) (le_max_left _ _)
  have hgm : T g = v := by
    funext i
    have hconst : T (ContinuousMap.const J ε) i = ε * mass i := by
      rw [hT]
      simp [mass, intervalIntegral.integral_mul_const, mul_comm]
    change T (ContinuousMap.const J ε + ∑ i, c i • B i) i = v i
    rw [map_add, Pi.add_apply, hconst, hsum, show c i = (v i - ε * mass i) / m i from rfl,
      div_mul_cancel₀ _ (hm i).ne']
    ring
  let P := (polynomialFunctions J).toSubmodule
  have hP : Dense (P : Set C(J, ℝ)) := fun f =>
    continuousMap_mem_polynomialFunctions_closure a b f
  obtain ⟨p', hp', hmoment, hnorm⟩ := dense_exact_fiber P hP T hsurj g hε
  have hp'' : p' ∈ Set.range (Polynomial.toContinuousMapOnAlgHom J) := by
    rw [← polynomialFunctions_coe]
    exact hp'
  obtain ⟨p, rfl⟩ := hp''
  refine ⟨p, ?_, ?_⟩
  · intro t ht
    have h := (ContinuousMap.norm_lt_iff _ hε).mp hnorm (⟨t, ht⟩ : J)
    have hr : |p.eval t - g ⟨t, ht⟩| < ε := h
    linarith [(abs_lt.mp hr).1, hg ⟨t, ht⟩]
  · intro i
    have heq : T (Polynomial.toContinuousMapOnAlgHom J p) i = v i :=
      congrFun (hmoment.trans hgm) i
    rw [← heq, hT]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (hx i i.isLt).le]
    intro t ht
    simp [projIcc_of_mem hab (hrange i ht)]

noncomputable def primitive (q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ q.support, monomial (i + 1) (q.coeff i / (i + 1 : ℕ))

lemma derivative_primitive (q : Polynomial ℝ) : (primitive q).derivative = q := by
  classical
  unfold primitive
  rw [derivative_sum]
  conv_rhs => rw [q.as_sum_support]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_monomial]
  simp only [add_tsub_cancel_right]
  congr 1
  exact div_mul_cancel₀ _ (by positivity)

end CriticalInterpolation

open CriticalInterpolation Polynomial Set MeasureTheory Topology

theorem OMA.solution : type_of% @OMA.S_mo_244746.main := by
  intro n x y hx hy
  by_cases hzero : n = 0
  · subst n
    refine ⟨Polynomial.C (y 0), ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      simp [hi0]
    · intro t h₁ h₂
      exact (h₁.not_ge h₂.le).elim
  have hn : 0 < n := Nat.pos_of_ne_zero hzero
  let diff (i : ℕ) := y (i + 1) - y i
  let s (i : ℕ) : ℝ := if 0 < diff i then 1 else -1
  have hdiff (i : ℕ) (hi : i < n) : diff i ≠ 0 := by
    intro he
    have h := hy (i + 1) i (by omega) (by omega) (sub_eq_zero.mp he)
    omega
  obtain ⟨q, hqroot, hqsign, _⟩ := base_polynomial n x s hn hx
    (fun i _ => by unfold s; split <;> simp)
  let w (t : ℝ) := |q.eval t|
  have hw : Continuous w := q.continuous.abs
  have hwpos (i : ℕ) (hi : i < n) (t : ℝ) (ht : t ∈ Ioo (x i) (x (i + 1))) :
      0 < w t := abs_pos.mpr <| fun he => by
        have h := hqsign i hi t ht
        rw [he, mul_zero] at h
        exact lt_irrefl _ h
  obtain ⟨r, hr, hrmoment⟩ :=
    positive_moment_polynomial hn x hx w hw (fun _ => abs_nonneg _)
      hwpos (fun i => |diff i|) (fun i => abs_pos.mpr (hdiff i i.isLt))
  let v := q * r
  let p := primitive v + C (y 0 - (primitive v).eval (x 0))
  have hd : p.derivative = v := by simp [p, derivative_primitive]
  have hchange (i : Fin n) : p.eval (x (i + 1)) - p.eval (x i) = diff i := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => p.hasDerivAt t)
      (p.derivative.continuous.intervalIntegrable (x i) (x (i + 1))), hd]
    have hsign (t : ℝ) (ht : t ∈ Icc (x i) (x (i + 1))) : q.eval t = s i * w t := by
      rcases ht.1.eq_or_lt with he | hlt
      · rw [← he, (hqroot (x i)).mpr ⟨i, i.isLt.le, rfl⟩]
        simp [w, (hqroot (x i)).mpr ⟨i, i.isLt.le, rfl⟩]
      rcases ht.2.eq_or_lt with he | hlt'
      · rw [he, (hqroot (x (i + 1))).mpr ⟨i + 1, Nat.succ_le_of_lt i.isLt, rfl⟩]
        simp [w, (hqroot (x (i + 1))).mpr ⟨i + 1, Nat.succ_le_of_lt i.isLt, rfl⟩]
      have h := hqsign i i.isLt t ⟨hlt, hlt'⟩
      by_cases hs : 0 < diff i
      · simp only [s, if_pos hs, one_mul] at h ⊢
        exact (abs_of_pos h).symm
      · simp only [s, if_neg hs, neg_one_mul] at h ⊢
        rw [show w t = -q.eval t from abs_of_neg (by linarith)]
        ring
    have heq : (∫ t in x i..x (i + 1), v.eval t) =
        ∫ t in x i..x (i + 1), s i * (w t * r.eval t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (hx i i.isLt).le]
      intro t ht
      simp only [v, eval_mul, hsign t ht, mul_assoc]
    rw [heq, intervalIntegral.integral_const_mul, hrmoment]
    by_cases hh : 0 < diff i
    · simp [s, hh, abs_of_pos hh]
    · have hh' : diff i < 0 := (le_of_not_gt hh).lt_of_ne (hdiff i i.isLt)
      simp [s, hh, abs_of_neg hh']
  have hvalues (i : ℕ) (hi : i ≤ n) : p.eval (x i) = y i := by
    induction i with
    | zero => simp [p]
    | succ j ih =>
      have ht := hchange ⟨j, by omega⟩
      have hprev := ih (by omega)
      change p.eval (x (j + 1)) - p.eval (x j) = y (j + 1) - y j at ht
      linarith
  refine ⟨p, fun i hi => ⟨hvalues i hi, ?_⟩, ?_⟩
  · rw [hd]
    simp [v, (hqroot (x i)).mpr ⟨i, hi, rfl⟩]
  · intro t h₁ h₂
    have htr := (hr t ⟨h₁.le, h₂.le⟩).ne'
    rw [hd]
    simp [v, htr, hqroot]
