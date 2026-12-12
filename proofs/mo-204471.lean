import OMAStatements.S_mo_204471

-- Crux: for every n : ℕ with 2 ≤ n, every r L : ℝ with 0 < r and 0 < L,
-- and every e b : V n with ‖e‖ = r and ‖b‖ < r * L,
-- there exists a continuous v : ℝ → V n such that
-- (∀ t : ℝ, ‖v t‖ = r), (∀ t : ℝ, t ≤ 0 ∨ L ≤ t → v t = e),
-- and the interval integral of v from 0 to L is b.

noncomputable section

open Real Set Filter Topology MeasureTheory
open scoped NNReal
open OMA.S_mo_204471

namespace OMA.Mo204471

private theorem T_pos : 0 < T := by unfold T; positivity

private theorem mesh_pos {N : ℕ} (hN : 0 < N) : 0 < mesh N :=
  div_pos T_pos (Nat.cast_pos.mpr hN)

private theorem time_zero (N : ℕ) : time N 0 = 0 := by simp [time]

private theorem time_succ (N i : ℕ) : time N (i + 1) = time N i + mesh N := by
  simp [time, Nat.cast_add, add_mul]

private theorem time_end {N : ℕ} (hN : 0 < N) : time N N = T := by
  have h : (N : ℝ) ≠ 0 := by positivity
  unfold time mesh
  field_simp

private theorem loop_dist {n : ℕ} {r : ℝ} {f : ℝ → V n} (hf : Loop r f) :
    ∀ t u, dist (f t) (f u) ≤ r * dist t u := by
  have hr : 0 ≤ r := hf.2.2 0 ▸ norm_nonneg _
  let R : ℝ≥0 := ⟨r, hr⟩
  have h : LipschitzWith R f := lipschitzWith_of_nnnorm_deriv_le hf.2.1 fun t => by
    exact_mod_cast (hf.2.2 t).le
  exact h.dist_le_mul

private def splice {E : Type*} (a : ℝ) (f g : ℝ → E) (t : ℝ) : E :=
  if t ≤ a then f t else g t

private theorem continuous_splice {E : Type*} [TopologicalSpace E]
    {a : ℝ} {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) (h : f a = g a) :
    Continuous (splice a f g) := by
  apply Continuous.if_le hf hg continuous_id continuous_const
  intro t ht
  change t = a at ht
  subst t
  exact h

private theorem integral_splice_left {n : ℕ} {a c b : ℝ} {f g : ℝ → V n}
    (hac : a ≤ c) (hcb : c ≤ b) :
    (∫ t in a..c, splice b f g t) = ∫ t in a..c, f t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hac]
  intro t ht
  exact if_pos (ht.2.trans hcb)

private theorem integral_splice_right {n : ℕ} {a c b : ℝ} {f g : ℝ → V n}
    (hba : b ≤ a) (hac : a ≤ c) (hb : f b = g b) :
    (∫ t in a..c, splice b f g t) = ∫ t in a..c, g t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hac]
  intro t ht
  by_cases h : t ≤ b
  · have e : t = b := le_antisymm h (hba.trans ht.1)
    subst t
    simpa [splice] using hb
  · exact if_neg h

private theorem shifted_integral {n : ℕ} (f : ℝ → V n) (a : ℝ) :
    (∫ t in a..a+1, f (t-a)) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_sub_right]
  congr 1 <;> ring

private theorem unit_bend {n : ℕ} (hn : 2 ≤ n) {e d : V n}
    (he : ‖e‖ = 1) (hd : ‖d‖ = 1) {h : ℝ} (hh : 0 ≤ h) :
    ∃ v : ℝ → V n, Continuous v ∧ (∀ t, ‖v t‖ = 1) ∧
      (∀ t, t ≤ 0 ∨ 4+h ≤ t → v t = e) ∧ (∫ t in (0 : ℝ)..4+h, v t) = h • d := by
  have hr : 1 < Module.rank ℝ (V n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have hp := isPathConnected_sphere hr (0 : V n) (by norm_num : (0 : ℝ) ≤ 1)
  have em : e ∈ Metric.sphere (0 : V n) 1 := by simpa using he
  have dm : d ∈ Metric.sphere (0 : V n) 1 := by simpa using hd
  have nm : -e ∈ Metric.sphere (0 : V n) 1 := by simpa using he
  obtain ⟨P, hP⟩ := hp.joinedIn e em d dm
  obtain ⟨Q, hQ⟩ := hp.joinedIn d dm (-e) nm
  let A : ℝ → V n := P.extend
  let B : ℝ → V n := fun t => Q.extend (t-(1+h))
  let C : ℝ → V n := fun t => -P.extend (t-(2+h))
  let D : ℝ → V n := fun t => -Q.extend (t-(3+h))
  have hA : Continuous A := P.continuous_extend
  have hB : Continuous B := Q.continuous_extend.comp (continuous_id.sub continuous_const)
  have hC : Continuous C := (P.continuous_extend.comp (continuous_id.sub continuous_const)).neg
  have hD : Continuous D := (Q.continuous_extend.comp (continuous_id.sub continuous_const)).neg
  have hAB : A 1 = d := by simp [A]
  have hBB : B (1+h) = d := by simp [B]
  have hBC : B (2+h) = C (2+h) := by
    have H : (2+h)-(1+h)=1 := by ring
    simp [B, C, H]
  have hCD : C (3+h) = D (3+h) := by
    have H : (3+h)-(2+h)=1 := by ring
    simp [C, D, H]
  let F := splice 1 A (fun _ => d)
  let G := splice (1+h) F B
  let H := splice (2+h) G C
  let v := splice (3+h) H D
  have FG : F (1+h) = B (1+h) := by
    rw [hBB]
    by_cases H : 1+h ≤ 1
    · have E : 1+h = 1 := by linarith
      rw [E]
      simpa [F, splice] using hAB
    · exact if_neg H
  have GH : G (2+h) = C (2+h) := by
    change (if 2+h ≤ 1+h then _ else _) = _
    rw [if_neg (by linarith : ¬2+h ≤ 1+h), hBC]
  have HV : H (3+h) = D (3+h) := by
    change (if 3+h ≤ 2+h then _ else _) = _
    rw [if_neg (by linarith : ¬3+h ≤ 2+h), hCD]
  have fcont : Continuous F := continuous_splice hA continuous_const hAB
  have gcont : Continuous G := continuous_splice fcont hB FG
  have hcont : Continuous H := continuous_splice gcont hC GH
  have vcont : Continuous v := continuous_splice hcont hD HV
  refine ⟨v, vcont, ?_, ?_, ?_⟩
  · have pn (t : ℝ) : ‖P.extend t‖ = 1 := by
      have hm : P.extend t ∈ range P.extend := mem_range_self t
      rw [P.extend_range] at hm
      obtain ⟨u, hu⟩ := hm
      simpa [← hu] using hP u
    have qn (t : ℝ) : ‖Q.extend t‖ = 1 := by
      have hm : Q.extend t ∈ range Q.extend := mem_range_self t
      rw [Q.extend_range] at hm
      obtain ⟨u, hu⟩ := hm
      simpa [← hu] using hQ u
    intro t
    simp only [v, H, G, F, splice]
    split_ifs <;> simp [A, B, C, D, pn, qn, hd]
  · intro t ht
    rcases ht with ht | ht
    · have h1 : t ≤ 1 := by linarith
      have h2 : t ≤ 1+h := by linarith
      have h3 : t ≤ 2+h := by linarith
      have h4 : t ≤ 3+h := by linarith
      simp [v, H, G, F, splice, h1, h2, h3, h4, A, P.extend_of_le_zero ht]
    · have h4 : ¬t ≤ 3+h := by linarith
      have hq : 1 ≤ t-(3+h) := by linarith
      simp [v, splice, h4, D, Q.extend_of_one_le hq]
  · have iF : (∫ t in (0 : ℝ)..1+h, F t) = (∫ t in (0 : ℝ)..1, A t) + h • d := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (fcont.intervalIntegrable (a := 0) (b := 1))
        (fcont.intervalIntegrable (a := 1) (b := 1+h))]
      rw [show (∫ t in (0 : ℝ)..1, F t) = ∫ t in (0 : ℝ)..1, A t from
        integral_splice_left (by norm_num) le_rfl]
      rw [show (∫ t in (1 : ℝ)..1+h, F t) = ∫ _ in (1 : ℝ)..1+h, d from
        integral_splice_right le_rfl (by linarith) hAB, intervalIntegral.integral_const]
      congr 2 <;> ring
    have iG : (∫ t in (0 : ℝ)..2+h, G t) =
        (∫ t in (0 : ℝ)..1+h, F t) + ∫ t in 1+h..2+h, B t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (gcont.intervalIntegrable (a := 0) (b := 1+h))
        (gcont.intervalIntegrable (a := 1+h) (b := 2+h))]
      rw [show (∫ t in (0 : ℝ)..1+h, G t) = ∫ t in (0 : ℝ)..1+h, F t from
        integral_splice_left (by linarith) le_rfl,
        show (∫ t in 1+h..2+h, G t) = ∫ t in 1+h..2+h, B t from
        integral_splice_right le_rfl (by linarith) FG]
    have iH : (∫ t in (0 : ℝ)..3+h, H t) =
        (∫ t in (0 : ℝ)..2+h, G t) + ∫ t in 2+h..3+h, C t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (a := 0) (b := 2+h))
        (hcont.intervalIntegrable (a := 2+h) (b := 3+h))]
      rw [show (∫ t in (0 : ℝ)..2+h, H t) = ∫ t in (0 : ℝ)..2+h, G t from
        integral_splice_left (by linarith) le_rfl,
        show (∫ t in 2+h..3+h, H t) = ∫ t in 2+h..3+h, C t from
        integral_splice_right le_rfl (by linarith) GH]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (vcont.intervalIntegrable (a := 0) (b := 3+h))
      (vcont.intervalIntegrable (a := 3+h) (b := 4+h))]
    rw [show (∫ t in (0 : ℝ)..3+h, v t) = ∫ t in (0 : ℝ)..3+h, H t from
      integral_splice_left (by linarith) le_rfl,
      show (∫ t in 3+h..4+h, v t) = ∫ t in 3+h..4+h, D t from
      integral_splice_right le_rfl (by linarith) HV, iH, iG, iF]
    have intB : (∫ t in 1+h..2+h, B t) = ∫ t in (0 : ℝ)..1, Q.extend t := by
      rw [show 2+h = (1+h)+1 by ring]
      exact shifted_integral _ _
    have intC : (∫ t in 2+h..3+h, C t) = -(∫ t in (0 : ℝ)..1, A t) := by
      simp only [C, intervalIntegral.integral_neg]
      rw [show 3+h = (2+h)+1 by ring, shifted_integral]
    have intD : (∫ t in 3+h..4+h, D t) = -(∫ t in (0 : ℝ)..1, Q.extend t) := by
      simp only [D, intervalIntegral.integral_neg]
      rw [show 4+h = (3+h)+1 by ring, shifted_integral]
    rw [intB, intC, intD]
    abel

private theorem bend {n : ℕ} (hn : 2 ≤ n) {r L : ℝ} (hr : 0 < r) (hL : 0 < L)
    {e b : V n} (he : ‖e‖ = r) (hb : ‖b‖ < r * L) :
    ∃ v : ℝ → V n, Continuous v ∧ (∀ t, ‖v t‖ = r) ∧
      (∀ t, t ≤ 0 ∨ L ≤ t → v t = e) ∧ (∫ t in (0 : ℝ)..L, v t) = b := by
  let q := (L - ‖b‖ / r) / 4
  have hq : 0 < q := by
    dsimp [q]
    have : ‖b‖ / r < L := (div_lt_iff₀ hr).2 (by simpa [mul_comm] using hb)
    linarith
  have he' : ‖r⁻¹ • e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), he, inv_mul_cancel₀ hr.ne']
  let d := if b = 0 then r⁻¹ • e else ‖b‖⁻¹ • b
  have hd : ‖d‖ = 1 := by
    by_cases h : b = 0
    · simpa [d, h] using he'
    · have H : 0 < ‖b‖ := norm_pos_iff.mpr h
      simp [d, h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr H), inv_mul_cancel₀ H.ne']
  have hbd : ‖b‖ • d = b := by
    by_cases h : b = 0
    · simp [d, h]
    · simp [d, h, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr h).ne']
  let h := (‖b‖ / r) / q
  have hlen : L / q = 4 + h := by
    apply (div_eq_iff hq.ne').2
    have hh : h * q = ‖b‖ / r := div_mul_cancel₀ _ hq.ne'
    linarith [show 4*q = L - ‖b‖/r by dsimp [q]; ring]
  obtain ⟨v, hv, hvn, hve, hvi⟩ :=
    unit_bend hn he' hd (show 0 ≤ h by exact div_nonneg (div_nonneg (norm_nonneg _) hr.le) hq.le)
  refine ⟨fun t => r • v (t/q), (hv.comp (continuous_id.div_const q)).const_smul r, ?_, ?_, ?_⟩
  · intro t
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hvn]
  · intro t ht
    have ht' : t/q ≤ 0 ∨ 4+h ≤ t/q := ht.imp
      (fun H => div_nonpos_of_nonpos_of_nonneg H hq.le)
      (fun H => hlen ▸ div_le_div_of_nonneg_right H hq.le)
    change r • v (t/q) = e
    rw [hve _ ht', smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_div v hq.ne', zero_div, hlen, hvi]
    rw [smul_smul, smul_smul]
    convert hbd using 2
    dsimp [h]
    field_simp

private theorem time_mono {N : ℕ} (hN : 0 < N) : Monotone (time N) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (mesh_pos hN).le

private theorem norm_box_pos {n : ℕ} (x : ℝ → V n) : 0 < box x := by
  unfold box
  linarith [norm_nonneg (x 0), T_pos]

private theorem dimension_of_loop {n : ℕ} {x : ℝ → V n} (hx : Loop 1 x) : 2 ≤ n := by
  by_contra! hn
  have hs (i j : Fin n) : i = j := by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  by_cases h : Nonempty (Fin n)
  · obtain ⟨i⟩ := h
    let f : V n →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
    obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_zero (f := fun t => f (x t))
      (f' := fun t => f (deriv x t)) T_pos
      (f.continuous.comp hx.2.1.continuous).continuousOn
      (congrArg f (by simpa using (hx.1 0).symm))
      (fun t _ => f.hasFDerivAt.comp_hasDerivAt t (hx.2.1 t).hasDerivAt)
    have hz : deriv x t = 0 := by
      ext j
      rw [hs j i]
      exact ht
    simpa [hz] using hx.2.2 t
  · have hz : deriv x 0 = 0 := by
      ext i
      exact (h ⟨i⟩).elim
    simpa [hz] using hx.2.2 0

private theorem grid_velocity {n N : ℕ} (hn : 2 ≤ n) (hN : 0 < N) {r : ℝ}
    (hr : 0 < r) {e : V n} (he : ‖e‖ = r) (a : ℕ → V n)
    (ha : ∀ i < N, ‖a (i+1) - a i‖ < r * mesh N) :
    ∃ v : ℝ → V n, Continuous v ∧ (∀ t, ‖v t‖ = r) ∧ v 0 = e ∧ v T = e ∧
      ∀ i ≤ N, (∫ t in (0 : ℝ)..time N i, v t) = a i - a 0 := by
  have aux (k : ℕ) (hk : k ≤ N) :
      ∃ v : ℝ → V n, Continuous v ∧ (∀ t, ‖v t‖ = r) ∧
        (∀ t, t ≤ 0 ∨ time N k ≤ t → v t = e) ∧
        ∀ i ≤ k, (∫ t in (0 : ℝ)..time N i, v t) = a i - a 0 := by
    induction k with
    | zero =>
        refine ⟨fun _ => e, continuous_const, fun _ => he, fun _ _ => rfl, ?_⟩
        intro i hi
        have : i = 0 := by omega
        subst i
        simp [time_zero]
    | succ k ih =>
        obtain ⟨v, hv, hvn, hve, hvint⟩ := ih (by omega)
        obtain ⟨w, hw, hwn, hwe, hwint⟩ := bend hn hr (mesh_pos hN) he (ha k (by omega))
        let c := time N k
        let f := splice c v (fun t => w (t-c))
        have hc : 0 ≤ c := by simpa [c, time_zero] using time_mono hN (Nat.zero_le k)
        have hj : v c = w (c-c) := by rw [hve _ (Or.inr le_rfl), sub_self, hwe _ (Or.inl le_rfl)]
        have hf : Continuous f := continuous_splice hv (hw.comp (continuous_id.sub continuous_const)) hj
        refine ⟨f, hf, ?_, ?_, ?_⟩
        · intro t
          simp only [f, splice]
          split_ifs <;> simp [hvn, hwn]
        · intro t ht
          rcases ht with ht | ht
          · exact (if_pos (ht.trans hc)).trans (hve _ (Or.inl ht))
          · rw [time_succ] at ht
            have hh : ¬t ≤ c := by dsimp [c]; linarith [mesh_pos hN]
            exact (if_neg hh).trans (hwe _ (Or.inr (by dsimp [c]; linarith)))
        · intro i hi
          by_cases hik : i ≤ k
          · rw [show (∫ t in (0 : ℝ)..time N i, f t) = ∫ t in (0 : ℝ)..time N i, v t from
              integral_splice_left (by simpa [time_zero] using time_mono hN (Nat.zero_le i))
                (time_mono hN hik), hvint _ hik]
          · have : i = k+1 := by omega
            subst i
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hf.intervalIntegrable (a := 0) (b := c)) (hf.intervalIntegrable (a := c) (b := time N (k+1)))]
            rw [show (∫ t in (0 : ℝ)..c, f t) = ∫ t in (0 : ℝ)..time N k, v t from
              integral_splice_left hc le_rfl, hvint k le_rfl]
            rw [show (∫ t in c..time N (k+1), f t) = ∫ t in c..time N (k+1), w (t-c) from
              integral_splice_right le_rfl (time_mono hN (Nat.le_succ k)) hj]
            rw [intervalIntegral.integral_comp_sub_right, time_succ, show time N k + mesh N - c = mesh N by
              dsimp [c]; ring, sub_self, hwint]
            abel
  obtain ⟨v, hv, hvn, hve, hvi⟩ := aux N le_rfl
  exact ⟨v, hv, hvn, hve _ (Or.inl le_rfl), hve _ (Or.inr (time_end hN).le), hvi⟩

private theorem period_reduce {A : Type*} {f : ℝ → A} (hf : Function.Periodic f T) (t : ℝ) :
    f (toIcoMod T_pos 0 t) = f t := by
  have e := toIcoMod_sub_self T_pos 0 t
  have hh : toIcoMod T_pos 0 t = t + (-toIcoDiv T_pos 0 t) • T := by
    exact (eq_add_of_sub_eq e).trans (add_comm _ _)
  rw [hh]
  exact hf.zsmul _ _

private theorem nodes_realize {n N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r)
    {x : ℝ → V n} (hx : Loop 1 x) {p : ℕ → V n} (hp : Nodes x r N p) :
    ∃ z, Realizes r N p z := by
  let c := 1 - (N : ℝ)⁻¹
  let a : ℕ → V n := fun i => c • p i
  have hcast : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcast' : (0 : ℝ) < N := by positivity
  have hc : 0 ≤ c := sub_nonneg.mpr (inv_le_one_of_one_le₀ hcast)
  have hc' : c < 1 := by dsimp [c]; linarith [inv_pos.mpr hcast']
  rcases hr.eq_or_lt with hr | hr
  · have hpi (i : ℕ) (hi : i ≤ N) : p i = p 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have H := hp.2.2 i (by omega)
        rw [← hr, zero_mul] at H
        exact (dist_le_zero.mp H).trans (ih (by omega))
    refine ⟨fun _ => a 0, ⟨fun _ => rfl, differentiable_const _, ?_⟩, ?_⟩
    · intro t
      simp [← hr]
    · intro i hi
      simp [a, c, hpi i hi]
  · let e := r • deriv x 0
    have he : ‖e‖ = r := by simp [e, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hx.2.2 0]
    have ha (i : ℕ) (hi : i < N) : ‖a (i+1) - a i‖ < r * mesh N := by
      have H := hp.2.2 i hi
      rw [dist_eq_norm] at H
      simp only [a, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left H hc).trans_lt
        (by simpa using mul_lt_mul_of_pos_right hc' (mul_pos hr (mesh_pos hN)))
    obtain ⟨v, hv, hvn, hv0, hvT, hvi⟩ := grid_velocity (dimension_of_loop hx) hN hr he a ha
    letI : Fact (0 < T) := ⟨T_pos⟩
    let w : ℝ → V n := fun t => AddCircle.liftIco T 0 v (t : AddCircle T)
    have hw : Continuous w :=
      (AddCircle.liftIco_zero_continuous (hv0.trans hvT.symm) hv.continuousOn).comp (AddCircle.continuous_mk' T)
    have hwp : Function.Periodic w T := by
      intro t
      change AddCircle.liftIco T 0 v ((t+T : ℝ) : AddCircle T) = _
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    have hwv (t : ℝ) (ht : t ∈ Icc 0 T) : w t = v t := by
      rcases ht.2.lt_or_eq with hh | hh
      · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, hh⟩
      · subst t
        have h0 : w 0 = v 0 := AddCircle.liftIco_zero_coe_apply ⟨le_rfl, T_pos⟩
        simpa [h0, hv0, hvT] using hwp 0
    have hwn (t : ℝ) : ‖w t‖ = r := by
      rw [← period_reduce hwp t, hwv _ (Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico T_pos 0 t))]
      exact hvn _
    have hwi (i : ℕ) (hi : i ≤ N) : (∫ t in (0 : ℝ)..time N i, w t) = a i - a 0 := by
      have h₀ : 0 ≤ time N i := by simpa [time_zero] using time_mono hN (Nat.zero_le i)
      have h₁ : time N i ≤ T := by simpa [time_end hN] using time_mono hN hi
      rw [← hvi i hi]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le h₀]
      exact fun t h => hwv t ⟨h.1, h.2.trans h₁⟩
    let z : ℝ → V n := fun t => a 0 + ∫ u in (0 : ℝ)..t, w u
    have hzd (t : ℝ) : HasDerivAt z (w t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 t) hw.stronglyMeasurable.stronglyMeasurableAtFilter
        hw.continuousAt).const_add _
    refine ⟨z, ⟨?_, fun t => (hzd t).differentiableAt, fun t => by rw [(hzd t).deriv]; exact hwn t⟩, ?_⟩
    · intro t
      have hI := hwi N le_rfl
      rw [time_end hN, show a N = a 0 by simp [a, hp.1], sub_self] at hI
      simp only [z]
      rw [hwp.intervalIntegral_add_eq_add 0 t (fun a b => hw.intervalIntegrable a b), zero_add, hI, add_zero]
    · intro i hi
      simp [z, hwi i hi, a, c]

private def Relaxed {n : ℕ} (r : ℝ) (f : ℝ → V n) : Prop :=
  Function.Periodic f T ∧ ∀ t u, dist (f t) (f u) ≤ r * dist t u

private theorem relaxed_cont {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {f : ℝ → V n}
    (hf : Relaxed r f) : Continuous f :=
  (show LipschitzWith ⟨r, hr⟩ f from LipschitzWith.of_dist_le_mul hf.2).continuous

private theorem relaxed_unit_bound {n : ℕ} {r : ℝ} (hr : r ≤ 1) {f : ℝ → V n}
    (hf : Relaxed r f) (t u : ℝ) : dist (f t) (f u) ≤ dist t u :=
  (hf.2 t u).trans (by nlinarith [dist_nonneg (x := t) (y := u)])

private theorem norm_interval_le {n : ℕ} {r : ℝ} (hr : r ≤ 1) {f : ℝ → V n}
    (hf : Relaxed r f) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖f t‖ ≤ ‖f 0‖ + T := by
  have H := dist_triangle (f t) (f 0) 0
  simp only [dist_zero_right] at H
  have D := relaxed_unit_bound hr hf t 0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at D
  linarith [ht.2]

private theorem input_bound {n : ℕ} {x : ℝ → V n} (hx : Relaxed 1 x) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ‖x t‖ ≤ B x := by
  have := norm_interval_le le_rfl hx ht
  unfold B box
  linarith [norm_nonneg (x 0), T_pos]

private theorem fit_exists {n N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r)
    (x : ℝ → V n) : ∃ p, Fit x r N p := by
  let S := score x N '' {p | Nodes x r N p}
  have H : Nodes x r N (fun _ => 0) := by
    refine ⟨rfl, by simpa using (norm_box_pos x).le, ?_⟩
    intro i hi
    simpa using mul_nonneg hr (mesh_pos hN).le
  have hne : S.Nonempty := ⟨_, ⟨fun _ => 0, H, rfl⟩⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact Finset.sum_nonneg fun i hi => mul_nonneg (mesh_pos hN).le (sq_nonneg _)
  obtain ⟨_, ⟨p, hp, rfl⟩, hs⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) (mesh_pos hN))
  exact ⟨p, hp, fun q hq => hs.le.trans (add_le_add (csInf_le hb ⟨q, hq, rfl⟩) le_rfl)⟩

private theorem node_bound {n N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ≤ 1)
    {x : ℝ → V n} {p : ℕ → V n} (hp : Nodes x r N p) {i : ℕ} (hi : i ≤ N) :
    ‖p i‖ ≤ B x := by
  have H (k : ℕ) (hk : k ≤ N) : ‖p k‖ ≤ box x + time N k := by
    induction k with
    | zero => simpa [time_zero] using hp.2.1
    | succ k ih =>
      have h := dist_triangle (p (k+1)) (p k) 0
      simp only [dist_zero_right] at h
      have T := (hp.2.2 k (by omega)).trans (by simpa using mul_le_mul_of_nonneg_right hr (mesh_pos hN).le)
      rw [time_succ]
      linarith [ih (by omega)]
  have M := time_mono hN hi
  rw [time_end hN] at M
  exact (H i hi).trans (by unfold B; linarith)

private theorem mesh_limit : Tendsto mesh atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat T

private theorem err_limit {n : ℕ} (x : ℝ → V n) : Tendsto (err x) atTop (𝓝 0) := by
  change Tendsto (fun N => (2*T*K x + 1) * mesh N) atTop (𝓝 0)
  simpa only [mul_zero] using mesh_limit.const_mul (2*T*K x + 1)

private theorem quadrature {n N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    {x y : ℝ → V n} (hx : Relaxed 1 x) (hy : Relaxed r y) (hy0 : ‖y 0‖ ≤ box x)
    (p : ℕ → V n) (hp : ∀ i < N, ‖p i‖ ≤ B x)
    (ha : ∀ i < N, dist (y (time N i)) (p i) ≤ B x / T * mesh N) :
    |cost x y - score x N p| ≤ T * K x * mesh N := by
  let f := fun t => dist (x t) (y t) ^ 2
  have hf : Continuous f := ((relaxed_cont zero_le_one hx).dist (relaxed_cont hr hy)).pow 2
  have hm := mesh_pos hN
  have hb : 0 < B x := add_pos (norm_box_pos x) T_pos
  have H (i : ℕ) (hi : i < N) (t : ℝ) (ht : t ∈ Icc (time N i) (time N (i+1))) :
      |f t - dist (x (time N i)) (p i)^2| ≤ K x * mesh N := by
    have hi₀ : 0 ≤ time N i := by simpa [time_zero] using time_mono hN (Nat.zero_le i)
    have hi₁ : time N (i+1) ≤ T := by
      rw [← time_end hN]
      exact time_mono hN (by omega)
    have ht' : t ∈ Icc 0 T := ⟨hi₀.trans ht.1, ht.2.trans hi₁⟩
    have hui : time N i ∈ Icc 0 T := ⟨hi₀, ht.1.trans ht'.2⟩
    have Ht : dist t (time N i) ≤ mesh N := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have := ht.2
      rw [time_succ] at this
      linarith
    have dy := dist_triangle (y t) (y (time N i)) (p i)
    have hdy := (relaxed_unit_bound hr₁ hy t (time N i)).trans Ht
    have hdx := (relaxed_unit_bound le_rfl hx t (time N i)).trans Ht
    let a := dist (x t) (y t)
    let b := dist (x (time N i)) (p i)
    have hab : |a-b| ≤ (2+B x/T)*mesh N := by
      have D := dist_dist_dist_le (x t) (y t) (x (time N i)) (p i)
      rw [Real.dist_eq] at D
      dsimp [a, b]
      linarith [ha i hi]
    have ham : a ≤ 2 * B x := by
      have D := dist_triangle (x t) 0 (y t)
      rw [dist_zero_right, dist_zero_left] at D
      dsimp [a]
      have Y : ‖y t‖ ≤ B x := (norm_interval_le hr₁ hy ht').trans (add_le_add hy0 le_rfl)
      linarith [input_bound hx ht', Y]
    have hbm : b ≤ 2 * B x := by
      have D := dist_triangle (x (time N i)) 0 (p i)
      rw [dist_zero_right, dist_zero_left] at D
      dsimp [b]
      linarith [input_bound hx hui, hp i hi]
    have hn : 0 ≤ a+b := add_nonneg dist_nonneg dist_nonneg
    change |a^2-b^2| ≤ _
    rw [show a^2-b^2 = (a-b)*(a+b) by ring, abs_mul, abs_of_nonneg hn]
    calc
      |a-b| * (a+b) ≤ ((2+B x/T)*mesh N) * (4*B x) :=
        mul_le_mul hab (by linarith) hn ((abs_nonneg _).trans hab)
      _ = K x * mesh N := by unfold K; ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := f) (a := time N) (n := N) (μ := volume) (fun k _ => hf.intervalIntegrable (time N k) (time N (k+1)))
  rw [time_zero, time_end hN] at hsum
  unfold cost score
  change |(∫ t in (0 : ℝ)..T, f t) - _| ≤ _
  rw [← hsum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range N,
        |(∫ t in time N i..time N (i+1), f t) - mesh N * dist (x (time N i)) (p i)^2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N, mesh N * (K x * mesh N) := by
      apply Finset.sum_le_sum
      intro i hi
      let b := dist (x (time N i)) (p i)^2
      have hs : time N i ≤ time N (i+1) := time_mono hN (Nat.le_succ i)
      have L : time N (i+1) - time N i = mesh N := by rw [time_succ]; ring
      have hc : Continuous (fun t => f t - b) := hf.sub continuous_const
      change |(∫ t in time N i..time N (i+1), f t) - mesh N * b| ≤ _
      have Ic : (∫ _t in time N i..time N (i+1), b) = mesh N * b := by
        rw [intervalIntegral.integral_const, L, smul_eq_mul]
      rw [← Ic, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
      apply (intervalIntegral.abs_integral_le_integral_abs hs).trans
      calc
        _ ≤ ∫ _t in time N i..time N (i+1), K x * mesh N :=
          intervalIntegral.integral_mono_on hs (hc.abs.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) (H i (Finset.mem_range.mp hi))
        _ = _ := by rw [intervalIntegral.integral_const, L, smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have HH := time_end hN
      change (N : ℝ) * mesh N = T at HH
      calc
        (N : ℝ) * (mesh N * (K x * mesh N)) = ((N : ℝ) * mesh N) * K x * mesh N := by ring
        _ = _ := by rw [HH]

private theorem sample_nodes {n N : ℕ} (hN : 0 < N) {r : ℝ} {x y : ℝ → V n}
    (hy : Relaxed r y) (hy0 : ‖y 0‖ ≤ box x) : Nodes x r N (fun i => y (time N i)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [time_end hN, time_zero] using hy.1 0
  · simpa [time_zero] using hy0
  · intro i hi
    refine (hy.2 _ _).trans_eq ?_
    rw [time_succ, Real.dist_eq, add_sub_cancel_left, abs_of_pos (mesh_pos hN)]

private theorem quad_sample {n N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    {x y : ℝ → V n} (hx : Relaxed 1 x) (hy : Relaxed r y) (hy0 : ‖y 0‖ ≤ box x) :
    |cost x y - score x N (fun i => y (time N i))| ≤ T * K x * mesh N := by
  apply quadrature hN hr hr₁ hx hy hy0 _
  · intro i hi
    exact node_bound hN hr₁ (sample_nodes hN hy hy0) hi.le
  · intro i hi
    simp only [dist_self]
    exact mul_nonneg (div_nonneg (add_pos (norm_box_pos x) T_pos).le T_pos.le) (mesh_pos hN).le

private theorem quad_realizer {n N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    {x z : ℝ → V n} (hx : Relaxed 1 x) {p : ℕ → V n} (hp : Nodes x r N p)
    (hz : Realizes r N p z) : |cost x z - score x N p| ≤ T * K x * mesh N := by
  have hcast : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcast' : (0 : ℝ) < N := by positivity
  let c := (1 - (N : ℝ)⁻¹)
  have hc : 0 ≤ c := sub_nonneg.mpr (inv_le_one_of_one_le₀ hcast)
  have hc' : c ≤ 1 := sub_le_self _ (inv_nonneg.mpr hcast'.le)
  have hz0 := hz.2 0 (Nat.zero_le N)
  rw [time_zero] at hz0
  have H0 : ‖z 0‖ ≤ box x := by
    rw [hz0, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc').trans hp.2.1
  apply quadrature hN hr hr₁ hx ⟨hz.1.1, loop_dist hz.1⟩ H0 _
  · intro i hi
    exact node_bound hN hr₁ hp hi.le
  · intro i hi
    rw [hz.2 i hi.le, dist_eq_norm]
    have E : (1 - (N : ℝ)⁻¹) • p i - p i = (-(N : ℝ)⁻¹) • p i := by
      module
    rw [E, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hcast')]
    calc
      _ ≤ (N : ℝ)⁻¹ * B x := mul_le_mul_of_nonneg_left (node_bound hN hr₁ hp hi.le) (inv_nonneg.mpr hcast'.le)
      _ = _ := by unfold mesh; field_simp [T_pos.ne'] <;> ring

private theorem relaxed_min {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    {x : ℝ → V n} (hx : Relaxed 1 x) :
    ∃ y, Relaxed r y ∧ ‖y 0‖ ≤ box x ∧ ∀ w, Relaxed r w → cost x y ≤ cost x w := by
  let S : Set (ℝ → V n) := {y | Relaxed r y ∧ ‖y 0‖ ≤ box x}
  have C : IsClosed S := by
    have C₁ : IsClosed {y : ℝ → V n | Function.Periodic y T} := by
      rw [show {y : ℝ → V n | Function.Periodic y T} =
        ⋂ t : ℝ, {y : ℝ → V n | y (t+T) = y t} by ext y; simp [Function.Periodic]]
      exact isClosed_iInter fun t => isClosed_eq (continuous_apply _) (continuous_apply _)
    have C₂ : IsClosed {y : ℝ → V n | ∀ t u, dist (y t) (y u) ≤ r * dist t u} := by
      rw [show {y : ℝ → V n | ∀ t u, dist (y t) (y u) ≤ r * dist t u} =
        ⋂ t : ℝ, ⋂ u : ℝ, {y : ℝ → V n | dist (y t) (y u) ≤ r * dist t u} by
          ext y; simp]
      exact isClosed_iInter fun t => isClosed_iInter fun u =>
        isClosed_le ((continuous_apply t).dist (continuous_apply u)) continuous_const
    exact (C₁.inter C₂).inter (isClosed_le (continuous_apply (0 : ℝ)).norm continuous_const)
  have CS : IsCompact S := by
    let A : Set (ℝ → V n) := {y | ∀ t : ℝ, y t ∈ Metric.closedBall (0 : V n) (box x + r * dist t 0)}
    have CA : IsCompact A := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
    refine CA.of_isClosed_subset C ?_
    intro y hy
    intro t
    refine Metric.mem_closedBall.mpr ?_
    have D := dist_triangle (y t) (y 0) 0
    have H := hy.1.2 t 0
    simp only [dist_zero_right] at H D ⊢
    linarith [hy.2]
  let q : ℕ → (ℝ → V n) → ℝ := fun N y => score x N (fun i => y (time N i))
  have cq (N : ℕ) : Continuous (q N) := by
    unfold q score
    exact continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((continuous_const.dist (continuous_apply (time N i))).pow 2)
  have lim : Tendsto (fun N => T * K x * mesh N) atTop (𝓝 0) := by
    simpa using mesh_limit.const_mul (T * K x)
  have hU : TendstoUniformlyOn q (cost x) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℕ), lim.eventually_lt_const hε] with N hn hlim
    intro y hy
    have H := quad_sample hn hr hr₁ hx hy.1 hy.2
    simpa only [Real.dist_eq, abs_sub_comm (q N y)] using H.trans_lt hlim
  have cCost : ContinuousOn (cost x) S :=
    hU.continuousOn (Eventually.of_forall (fun N => (cq N).continuousOn)).frequently
  have zS : (fun _ => (0 : V n)) ∈ S := by
    refine ⟨⟨fun _ => rfl, fun t u => ?_⟩, by simpa using (norm_box_pos x).le⟩
    simpa using mul_nonneg hr (dist_nonneg (x := t) (y := u))
  obtain ⟨y, hy, hyMin⟩ := CS.exists_isMinOn ⟨_, zS⟩ cCost
  refine ⟨y, hy.1, hy.2, ?_⟩
  intro w hw
  by_cases hw₀ : ‖w 0‖ ≤ box x
  · exact hyMin (show w ∈ S from ⟨hw, hw₀⟩)
  · refine (hyMin zS).trans ?_
    have cx := relaxed_cont zero_le_one hx
    have cw := relaxed_cont hr hw
    apply intervalIntegral.integral_mono_on T_pos.le
      ((cx.dist continuous_const).pow 2 |>.intervalIntegrable _ _)
      ((cx.dist cw).pow 2 |>.intervalIntegrable _ _)
    intro t ht
    have D := dist_triangle (w 0) (w t) 0
    have W := relaxed_unit_bound hr₁ hw t 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at W
    rw [dist_comm (w 0) (w t), dist_zero_right, dist_zero_right] at D
    have X := norm_interval_le le_rfl hx ht
    have E := dist_triangle (w t) (x t) 0
    rw [dist_comm (w t) (x t), dist_zero_right, dist_zero_right] at E
    have H : ‖x t‖ ≤ dist (x t) (w t) := by
      push_neg at hw₀
      unfold box at hw₀
      linarith [ht.2]
    change dist (x t) 0 ^ 2 ≤ dist (x t) (w t) ^ 2
    rw [dist_zero_right]
    exact pow_le_pow_left₀ (norm_nonneg _) H 2

private theorem threshold_pos {ε : ℝ} (hε : 0 < ε) : 0 < threshold ε := by
  have H : 0 < min T (ε/4) := lt_min T_pos (by positivity)
  unfold threshold
  exact div_pos (mul_pos H (sq_pos_of_pos (by linarith))) (by norm_num)

private theorem midpoint {n : ℕ} {r : ℝ} {y z : ℝ → V n}
    (hy : Relaxed r y) (hz : Relaxed r z) :
    Relaxed r (fun t => (1/2 : ℝ) • (y t + z t)) := by
  refine ⟨fun t => ?_, ?_⟩
  · change (1/2 : ℝ) • (y (t+T) + z (t+T)) = (1/2 : ℝ) • (y t + z t)
    rw [hy.1 t, hz.1 t]
  intro t u
  have D := norm_add_le (y t - y u) (z t - z u)
  have E : y t + z t - (y u + z u) = (y t - y u) + (z t - z u) := by abel
  have Y := hy.2 t u
  have Z := hz.2 t u
  simp only [dist_eq_norm] at Y Z ⊢
  rw [← smul_sub, E, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  linarith

private theorem cost_gap {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {x y z : ℝ → V n}
    (hx : Relaxed 1 x) (hy : Relaxed r y) (hz : Relaxed r z)
    (hmin : ∀ w, Relaxed r w → cost x y ≤ cost x w) :
    cost y z ≤ 2 * (cost x z - cost x y) := by
  let m : ℝ → V n := fun t => (1/2 : ℝ) • (y t + z t)
  have hm : Relaxed r m := midpoint hy hz
  have hineq := hmin m hm
  have H (t : ℝ) : 4 * dist (x t) (m t)^2 + dist (y t) (z t)^2 =
      2 * dist (x t) (y t)^2 + 2 * dist (x t) (z t)^2 := by
    have H := parallelogram_law_with_norm ℝ (x t - y t) (x t - z t)
    have E : (x t - y t) + (x t - z t) = (2 : ℝ) • (x t - m t) := by
      dsimp [m]
      module
    have F : (x t - y t) - (x t - z t) = z t - y t := by abel
    rw [E, F, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at H
    rw [dist_comm (y t) (z t)]
    simp only [dist_eq_norm]
    nlinarith
  have cx := relaxed_cont zero_le_one hx
  have cy := relaxed_cont hr hy
  have cz := relaxed_cont hr hz
  have cm := relaxed_cont hr hm
  have hf (f g : ℝ → V n) (cf : Continuous f) (cg : Continuous g) :
      Continuous (fun t => dist (f t) (g t)^2) := (cf.dist cg).pow 2
  have J : 4 * cost x m + cost y z = 2 * cost x y + 2 * cost x z := by
    unfold cost
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add ((hf _ _ cx cm).const_mul _ |>.intervalIntegrable _ _)
        ((hf _ _ cy cz).intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((hf _ _ cx cy).const_mul _ |>.intervalIntegrable _ _)
        ((hf _ _ cx cz).const_mul _ |>.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun t _ => H t)
  linarith

private theorem close_of_gap {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    {x y z : ℝ → V n} (hx : Relaxed 1 x) (hy : Relaxed r y) (hz : Relaxed r z)
    (hmin : ∀ w, Relaxed r w → cost x y ≤ cost x w)
    {δ : ℝ} (hδ : 0 < δ) (hg : cost x z - cost x y < threshold δ) :
    ∀ t, dist (z t) (y t) < δ := by
  intro t
  let u := toIcoMod T_pos 0 t
  have hu : u ∈ Icc 0 T := Ico_subset_Icc_self (by simpa [u] using toIcoMod_mem_Ico T_pos 0 t)
  rw [← period_reduce hy.1 t, ← period_reduce hz.1 t]
  change dist (z u) (y u) < δ
  by_contra! H
  let a := max 0 (u-δ/4)
  let b := min T (u+δ/4)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : b ≤ T := min_le_left _ _
  have hau : a ≤ u := max_le hu.1 (by linarith)
  have hub : u ≤ b := le_min hu.2 (by linarith)
  have hl : min T (δ/4) ≤ b-a := by
    dsimp only [a, b]
    rcases le_total (u-δ/4) 0 with hg₁ | hg₁ <;>
      rcases le_total T (u+δ/4) with hg₂ | hg₂
    · rw [max_eq_left hg₁, min_eq_left hg₂, sub_zero]
      exact min_le_left _ _
    · rw [max_eq_left hg₁, min_eq_right hg₂, sub_zero]
      exact (min_le_right _ _).trans (by linarith [hu.1])
    · rw [max_eq_right hg₁, min_eq_left hg₂]
      exact (min_le_right _ _).trans (by linarith [hu.2])
    · rw [max_eq_right hg₁, min_eq_right hg₂]
      exact (min_le_right _ _).trans (by linarith)
  let f := fun t => dist (y t) (z t)^2
  have cf : Continuous f := ((relaxed_cont hr hy).dist (relaxed_cont hr hz)).pow 2
  have hlow (t : ℝ) (ht : t ∈ Icc a b) : (δ/2)^2 ≤ f t := by
    have htu : dist t u ≤ δ/4 := by
      rw [Real.dist_eq, abs_le]
      constructor
      · have A : u-δ/4 ≤ t := (le_max_right 0 (u-δ/4)).trans ht.1
        linarith
      · have B : t ≤ u+δ/4 := ht.2.trans (min_le_right T (u+δ/4))
        linarith
    have E := dist_dist_dist_le (y u) (z u) (y t) (z t)
    rw [Real.dist_eq, dist_comm (y u) (y t), dist_comm (z u) (z t)] at E
    have K := (le_abs_self _).trans E
    rw [dist_comm] at H
    have F : δ/2 ≤ dist (y t) (z t) := by
      linarith [relaxed_unit_bound hr₁ hy t u, relaxed_unit_bound hr₁ hz t u]
    dsimp [f]
    gcongr
  have J := intervalIntegral.integral_mono_on (μ := volume) (hau.trans hub)
    (continuous_const.intervalIntegrable a b) (cf.intervalIntegrable a b) hlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at J
  have K := intervalIntegral.integral_mono_interval (μ := volume) ha (hau.trans hub) hb
    (Eventually.of_forall fun t => sq_nonneg (dist (y t) (z t))) (cf.intervalIntegrable 0 T)
  have M := (mul_le_mul_of_nonneg_right hl (sq_nonneg (δ/2))).trans (J.trans K)
  have G := cost_gap hr hx hy hz hmin
  change min T (δ/4) * (δ/2)^2 ≤ cost y z at M
  have hp := threshold_pos hδ
  unfold threshold at hg hp
  linarith

private theorem tangents_loop {n : ℕ} {r : ℝ} {y : ℝ → V n}
    (hper : Function.Periodic y T) : Tangents r y ↔ Loop r y := by
  constructor
  · intro h
    have hh (t : ℝ) : ∃ v, ‖v‖ = r ∧ HasDerivAt y v t := by
      obtain ⟨v, hv, hh⟩ := h t
      exact ⟨v, hv, hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa [slope_def_field, add_comm] using hh)⟩
    refine ⟨hper, fun t => ?_, fun t => ?_⟩
    · obtain ⟨_, _, h⟩ := hh t
      exact h.differentiableAt
    · obtain ⟨v, hv, h⟩ := hh t
      rwa [h.deriv]
  · intro h t
    refine ⟨deriv y t, h.2.2 t, ?_⟩
    simpa [slope_def_field, add_comm] using
      hasDerivAt_iff_tendsto_slope_zero.mp (h.2.1 t).hasDerivAt

private theorem grid_read {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let i := ⌊t / mesh N⌋₊
    i ≤ N ∧ dist t (time N i) < mesh N := by
  let i := ⌊t / mesh N⌋₊
  have hm := mesh_pos hN
  have hi₀ : time N i ≤ t :=
    (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg ht.1 hm.le))
  have hi₁ : t < time N i + mesh N := by
    have H := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one (t / mesh N))
    simpa [i, time, add_mul] using H
  refine ⟨?_, ?_⟩
  · by_contra! H
    have HH : (N : ℝ) < i := by exact_mod_cast H
    have D := mul_lt_mul_of_pos_right HH hm
    change time N N < time N i at D
    rw [time_end hN] at D
    linarith [ht.2]
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi₀)]
    linarith

end OMA.Mo204471

open OMA.Mo204471

theorem OMA.solution : type_of% @OMA.S_mo_204471.main := by
  intro n s x hs hx
  let r := 1 - s / T
  change (∀ N > 0, ∃ p, Fit x r N p) ∧
    (∀ N > 0, ∀ p, Fit x r N p → ∃ z, Realizes r N p z) ∧
    (∀ ε > 0, 0 < threshold ε) ∧ Tendsto mesh atTop (𝓝 0) ∧
    Tendsto (err x) atTop (𝓝 0) ∧ _
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one T_pos).2 hs.2)
  have hr₁ : r ≤ 1 := sub_le_self _ (div_nonneg hs.1 T_pos.le)
  have hxr : Relaxed 1 x := ⟨hx.1, loop_dist hx⟩
  have hex (N : ℕ) (hN : 0 < N) : ∃ p, Fit x r N p := fit_exists hN hr x
  have hrz (N : ℕ) (hN : 0 < N) (p : ℕ → V n) (hp : Fit x r N p) :
      ∃ z, Realizes r N p z := nodes_realize hN hr hx hp.1
  obtain ⟨y, hy, hy₀, hyMin⟩ := relaxed_min hr hr₁ hxr
  have hopt (N : ℕ) (hN : 0 < N) (p : ℕ → V n) (hp : Fit x r N p)
      (z : ℝ → V n) (hz : Realizes r N p z) :
      cost x y ≤ cost x z ∧ cost x z ≤ cost x y + err x N := by
    refine ⟨hyMin z ⟨hz.1.1, loop_dist hz.1⟩, ?_⟩
    have H := (abs_le.mp (quad_realizer hN hr hr₁ hxr hp.1 hz)).2
    have J := (abs_le.mp (quad_sample hN hr hr₁ hxr hy hy₀)).1
    have Q := hp.2 _ (sample_nodes hN hy hy₀)
    unfold err
    linarith
  have Hbest (w : ℝ → V n) (hw : Loop r w) : cost x y ≤ cost x w :=
    hyMin w ⟨hw.1, loop_dist hw⟩
  have Hunique (w : ℝ → V n) (hw : Optimal x r w) : w = y := by
    have hw' : Relaxed r w := ⟨hw.1.1, loop_dist hw.1⟩
    have eq : cost x w = cost x y := by
      refine le_antisymm ?_ (hyMin w hw')
      by_contra! H
      have E := (err_limit x).eventually_lt_const (sub_pos.mpr H)
      obtain ⟨N, hN, hE⟩ := ((eventually_gt_atTop (0 : ℕ)).and E).exists
      obtain ⟨p, hp⟩ := hex N hN
      obtain ⟨z, hz⟩ := hrz N hN p hp
      have H₁ := hw.2 z hz.1
      have H₂ := (hopt N hN p hp z hz).2
      linarith
    funext t
    apply dist_eq_zero.mp
    by_contra! H
    have hp : 0 < dist (w t) (y t) := lt_of_le_of_ne dist_nonneg (Ne.symm H)
    have hg : cost x w - cost x y < threshold (dist (w t) (y t)) := by
      rw [eq, sub_self]
      exact threshold_pos hp
    exact (lt_irrefl _) (close_of_gap hr hr₁ hxr hy hw' hyMin hp hg t)
  have Hiff (w : ℝ → V n) : Optimal x r w ↔ w = y ∧ Tangents r y := by
    constructor
    · intro hw
      have H := Hunique w hw
      subst w
      exact ⟨rfl, (tangents_loop hy.1).2 hw.1⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨(tangents_loop hy.1).1 ht, Hbest⟩
  refine ⟨hex, hrz, fun _ h => threshold_pos h, mesh_limit, err_limit x,
    y, hy.1, hy.2, hopt, ?_, Hbest, ?_, Hiff⟩
  · intro ε hε N hN hmesh herr p hp
    have hclose (z : ℝ → V n) (hz : Realizes r N p z) :
        ∀ t, dist (z t) (y t) < ε/2 := by
      apply close_of_gap hr hr₁ hxr hy ⟨hz.1.1, loop_dist hz.1⟩ hyMin (by linarith)
      have := (hopt N hN p hp z hz).2
      linarith
    obtain ⟨z, hz⟩ := hrz N hN p hp
    refine ⟨?_, fun w hw t => (hclose w hw t).trans (by linarith)⟩
    intro t ht
    obtain ⟨hi, hd⟩ := grid_read hN ht
    rw [readNode, ← hz.2 _ hi]
    have H := dist_triangle (z (time N ⌊t / mesh N⌋₊)) (z t) (y t)
    have D := relaxed_unit_bound hr₁ ⟨hz.1.1, loop_dist hz.1⟩ (time N ⌊t / mesh N⌋₊) t
    rw [dist_comm (time N ⌊t / mesh N⌋₊) t] at D
    linarith [hclose z hz t]
  · constructor
    · rintro ⟨w, hw⟩
      exact ((Hiff w).1 hw).2
    · intro ht
      exact ⟨y, (Hiff y).2 ⟨rfl, ht⟩⟩
