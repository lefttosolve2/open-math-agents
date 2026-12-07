import OMAStatements.S_mo_421355
import Mathlib

open MeasureTheory Set Filter
open scoped Topology Pointwise

namespace OMA_mo_421355

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Selector

private lemma bddBelow_inner_image {d : ℕ} {S : Set (Euc d)} (hS : IsCompact S) (w : Euc d) :
    BddBelow ((fun a : Euc d => inner ℝ a w) '' S) :=
  (hS.image (continuous_id.inner continuous_const)).bddBelow

private lemma sInf_inner_eq {d : ℕ} {S : Set (Euc d)} (hS : IsCompact S) (hSne : S.Nonempty)
    (w : Euc d) :
    ∃ a ∈ S, sInf ((fun x : Euc d => inner ℝ x w) '' S) = inner ℝ a w ∧
      ∀ b ∈ S, inner ℝ a w ≤ inner ℝ b w := by
  obtain ⟨a, haS, hamin⟩ := hS.exists_isMinOn hSne
    (f := fun x : Euc d => inner ℝ x w) (continuous_id.inner continuous_const).continuousOn
  refine ⟨a, haS, ?_, fun b hb => hamin hb⟩
  apply le_antisymm
  · exact csInf_le (bddBelow_inner_image hS w) ⟨a, haS, rfl⟩
  · exact le_csInf (hSne.image _) fun y hy => by rcases hy with ⟨b, hbS, rfl⟩; exact hamin hbS

private lemma continuous_sInf_inner {d : ℕ} {S : Set (Euc d)}
    (hS : IsCompact S) (hSne : S.Nonempty) :
    Continuous (fun w : Euc d => sInf ((fun a : Euc d => inner ℝ a w) '' S)) := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  set M := max R 0
  have hM0 : 0 ≤ M := le_max_right R 0
  have hbound : ∀ a ∈ S, ‖a‖ ≤ M := fun a ha =>
    (mem_closedBall_zero_iff.mp (hR ha)).trans (le_max_left R 0)
  have hdiff : ∀ w₁ w₂ : Euc d,
      sInf ((fun a : Euc d => inner ℝ a w₁) '' S) -
        sInf ((fun a : Euc d => inner ℝ a w₂) '' S) ≤ M * dist w₁ w₂ := by
    intro w₁ w₂
    obtain ⟨a₂, ha₂S, h₂eq, _⟩ := sInf_inner_eq hS hSne w₂
    have h₁le : sInf ((fun a : Euc d => inner ℝ a w₁) '' S) ≤ inner ℝ a₂ w₁ :=
      csInf_le (bddBelow_inner_image hS w₁) ⟨a₂, ha₂S, rfl⟩
    rw [h₂eq]
    have hcs : inner ℝ a₂ w₁ - inner ℝ a₂ w₂ ≤ M * dist w₁ w₂ := by
      rw [← inner_sub_right]
      calc
        inner ℝ a₂ (w₁ - w₂) ≤ |inner ℝ a₂ (w₁ - w₂)| := le_abs_self _
        _ ≤ ‖a₂‖ * ‖w₁ - w₂‖ := abs_real_inner_le_norm _ _
        _ ≤ M * dist w₁ w₂ := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hbound a₂ ha₂S) (norm_nonneg _)
    linarith
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun w' hw' => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hdiff w' w
  have h2 := hdiff w w'
  rw [dist_comm] at h2
  have hM1 : M * dist w' w < ε := by
    calc
      M * dist w' w ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hw'.le hM0
      _ < (M + 1) * (ε / (M + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  constructor <;> linarith

private def minSlice {d : ℕ} (A : Set (Euc d)) (w : Euc d) : Set (Euc d) :=
  {a ∈ A | inner ℝ a w = sInf ((fun x : Euc d => inner ℝ x w) '' A)}

private lemma isClosed_minSlice_inter {d : ℕ} {A : Set (Euc d)}
    (hA : IsCompact A) (hAne : A.Nonempty) (F : Set (Euc d)) (hF : IsClosed F) :
    IsClosed {w : Euc d | (minSlice A w ∩ F).Nonempty} := by
  by_cases hAF : (A ∩ F).Nonempty
  · have hEq : {w : Euc d | (minSlice A w ∩ F).Nonempty} =
        {w : Euc d | sInf ((fun x : Euc d => inner ℝ x w) '' (A ∩ F)) =
          sInf ((fun x : Euc d => inner ℝ x w) '' A)} := by
      ext w
      constructor
      · rintro ⟨a, ⟨haA, haMin⟩, haF⟩
        obtain ⟨c, _, hcEq, hcMin⟩ := sInf_inner_eq hA hAne w
        apply le_antisymm
        · exact (csInf_le (bddBelow_inner_image (hA.inter_right hF) w) ⟨a, ⟨haA, haF⟩, rfl⟩).trans
            haMin.le
        · exact le_csInf (hAF.image _) fun y hy => by
            rcases hy with ⟨b, ⟨hbA, _⟩, rfl⟩
            rw [hcEq]
            exact hcMin b hbA
      · intro hweq
        obtain ⟨a, haAF, haEq, _⟩ := sInf_inner_eq (hA.inter_right hF) hAF w
        refine ⟨a, ⟨haAF.1, ?_⟩, haAF.2⟩
        rw [← haEq, hweq]
    rw [hEq]
    exact isClosed_eq (continuous_sInf_inner (hA.inter_right hF) hAF) (continuous_sInf_inner hA hAne)
  · have hEmpty : {w : Euc d | (minSlice A w ∩ F).Nonempty} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨a, ⟨haA, _⟩, haF⟩
      exact hAF ⟨a, haA, haF⟩
    rw [hEmpty]
    exact isClosed_empty

open Classical in
private noncomputable def selStep {d : ℕ} (q : ℕ → Euc d) (m : ℕ) (S : Set (Euc d)) : Set (Euc d) :=
  let r : ℝ := 1 / (m + 1 : ℝ)
  if h : ∃ idx : ℕ, (S ∩ Metric.closedBall (q idx) r).Nonempty then
    S ∩ Metric.closedBall (q (@Nat.find _ (Classical.decPred _) h)) r
  else ∅

private noncomputable def selK {d : ℕ} (A : Set (Euc d)) (q : ℕ → Euc d) :
    ℕ → Euc d → Set (Euc d)
  | 0, w => minSlice A w
  | m + 1, w => selStep q m (selK A q m w)

private lemma exists_measurable_min_selector {d : ℕ} {A : Set (Euc d)}
    (hA : IsCompact A) (hAne : A.Nonempty) :
    ∃ g : Euc d → Euc d, Measurable g ∧ (∀ w, g w ∈ A) ∧
      ∀ w, ∀ a ∈ A, inner ℝ (g w) w ≤ inner ℝ a w := by
  have : Nonempty ↥A := hAne.to_subtype
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ↥A
  have hDne : D.Nonempty := hDd.nonempty
  have : Nonempty ↥D := hDne.to_subtype
  have : Countable ↥D := hDc.to_subtype
  obtain ⟨q0, hq0⟩ := exists_surjective_nat ↥D
  let q : ℕ → Euc d := fun j => (q0 j).1.1
  have hqA : ∀ j, q j ∈ A := fun j => (q0 j).1.2
  have hqDense : ∀ a ∈ A, ∀ r : ℝ, 0 < r → ∃ j : ℕ, dist a (q j) ≤ r := by
    intro a ha r hr
    have hopen : IsOpen (Metric.ball (⟨a, ha⟩ : ↥A) r) := Metric.isOpen_ball
    have hne : (Metric.ball (⟨a, ha⟩ : ↥A) r).Nonempty :=
      ⟨⟨a, ha⟩, Metric.mem_ball_self hr⟩
    obtain ⟨y, hyBall, hyD⟩ := hDd.inter_open_nonempty _ hopen hne
    obtain ⟨j, hj⟩ := hq0 ⟨y, hyD⟩
    refine ⟨j, ?_⟩
    have hy_eq : q j = y.1 := congrArg (fun z : ↥D => z.1.1) hj
    rw [hy_eq]
    have hdist : dist (y : ↥A) ⟨a, ha⟩ < r := Metric.mem_ball.mp hyBall
    simpa [Subtype.dist_eq, dist_comm] using hdist.le
  have hKprops : ∀ m w,
      (selK A q m w).Nonempty ∧ IsCompact (selK A q m w) ∧ selK A q m w ⊆ A := by
    intro m
    induction m with
    | zero =>
      intro w
      obtain ⟨a, haA, haEq, _⟩ := sInf_inner_eq hA hAne w
      refine ⟨⟨a, haA, haEq.symm⟩, ?_, fun x hx => hx.1⟩
      exact hA.inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    | succ m ih =>
      intro w
      obtain ⟨hne, hcomp, hsub⟩ := ih w
      obtain ⟨a, haK⟩ := hne
      have hex : ∃ idx : ℕ, (selK A q m w ∩ Metric.closedBall (q idx) (1 / (m + 1 : ℝ))).Nonempty := by
        obtain ⟨idx, hdist⟩ := hqDense a (hsub haK) (1 / (m + 1 : ℝ)) (by positivity)
        exact ⟨idx, a, haK, Metric.mem_closedBall.mpr hdist⟩
      change (selStep q m (selK A q m w)).Nonempty ∧ IsCompact (selStep q m (selK A q m w)) ∧
        selStep q m (selK A q m w) ⊆ A
      simp only [selStep, dif_pos hex]
      refine ⟨?_, hcomp.inter_right Metric.isClosed_closedBall, fun x hx => hsub hx.1⟩
      exact @Nat.find_spec _ (Classical.decPred _) hex
  have hKhas : ∀ m w,
      ∃ idx : ℕ, (selK A q m w ∩ Metric.closedBall (q idx) (1 / (m + 1 : ℝ))).Nonempty := by
    intro m w
    obtain ⟨a, haK⟩ := (hKprops m w).1
    obtain ⟨idx, hdist⟩ := hqDense a ((hKprops m w).2.2 haK) (1 / (m + 1 : ℝ)) (by positivity)
    exact ⟨idx, a, haK, Metric.mem_closedBall.mpr hdist⟩
  have hKmeas : ∀ m, ∀ F : Set (Euc d), IsClosed F →
      MeasurableSet {w : Euc d | (selK A q m w ∩ F).Nonempty} := by
    intro m
    induction m with
    | zero =>
      intro F hF
      exact (isClosed_minSlice_inter hA hAne F hF).measurableSet
    | succ m ih =>
      intro F hF
      let r : ℝ := 1 / (m + 1 : ℝ)
      have heq : {w : Euc d | (selK A q (m + 1) w ∩ F).Nonempty} =
          ⋃ idx : ℕ,
            ({w | (selK A q m w ∩ Metric.closedBall (q idx) r).Nonempty} ∩
              (⋂ j ∈ Finset.range idx,
                {w | (selK A q m w ∩ Metric.closedBall (q j) r).Nonempty}ᶜ) ∩
              {w | (selK A q m w ∩ (Metric.closedBall (q idx) r ∩ F)).Nonempty}) := by
        ext w
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_range,
          mem_compl_iff]
        have hstep : selK A q (m + 1) w =
            selK A q m w ∩ Metric.closedBall (q (@Nat.find _ (Classical.decPred _) (hKhas m w))) r := by
          change selStep q m (selK A q m w) = _
          simp only [selStep, dif_pos (hKhas m w)]
          rfl
        rw [hstep]
        constructor
        · rintro ⟨a, ⟨haK, haB⟩, haF⟩
          set k := @Nat.find _ (Classical.decPred _) (hKhas m w)
          refine ⟨k, ⟨⟨a, haK, haB⟩, fun j hj hne => ?_⟩, ⟨a, haK, haB, haF⟩⟩
          exact @Nat.find_min _ (Classical.decPred _) (hKhas m w) j hj hne
        · rintro ⟨idx, ⟨hex_idx, hmin_idx⟩, ⟨a, haK, haB, haF⟩⟩
          set kfind := @Nat.find _ (Classical.decPred _) (hKhas m w)
          have hfind : kfind = idx := by
            rcases lt_trichotomy kfind idx with hlt | heq | hgt
            · exact absurd (@Nat.find_spec _ (Classical.decPred _) (hKhas m w)) (hmin_idx kfind hlt)
            · exact heq
            · exact False.elim (@Nat.find_min _ (Classical.decPred _) (hKhas m w) idx hgt hex_idx)
          exact ⟨a, ⟨haK, hfind ▸ haB⟩, haF⟩
      rw [heq]
      refine MeasurableSet.iUnion fun idx => ?_
      refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
      · exact ih _ Metric.isClosed_closedBall
      · exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
          (ih _ Metric.isClosed_closedBall).compl
      · exact ih _ (Metric.isClosed_closedBall.inter hF)
  let idxSeq : ℕ → Euc d → ℕ := fun m w => @Nat.find _ (Classical.decPred _) (hKhas m w)
  let approx : ℕ → Euc d → Euc d := fun m w => q (idxSeq m w)
  have hidx_meas : ∀ m k : ℕ, MeasurableSet {w : Euc d | idxSeq m w = k} := by
    intro m k
    let r : ℝ := 1 / (m + 1 : ℝ)
    have heq : {w : Euc d | idxSeq m w = k} =
        {w | (selK A q m w ∩ Metric.closedBall (q k) r).Nonempty} ∩
          ⋂ j ∈ Finset.range k, {w | (selK A q m w ∩ Metric.closedBall (q j) r).Nonempty}ᶜ := by
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
      constructor
      · intro hfind
        subst hfind
        exact ⟨@Nat.find_spec _ (Classical.decPred _) (hKhas m w),
          fun j hj => @Nat.find_min _ (Classical.decPred _) (hKhas m w) j hj⟩
      · rintro ⟨hk, hmin⟩
        rcases lt_trichotomy (@Nat.find _ (Classical.decPred _) (hKhas m w)) k with hlt | heq | hgt
        · exact absurd (@Nat.find_spec _ (Classical.decPred _) (hKhas m w)) (hmin _ hlt)
        · exact heq
        · exact False.elim (@Nat.find_min _ (Classical.decPred _) (hKhas m w) k hgt hk)
    rw [heq]
    refine MeasurableSet.inter (hKmeas m _ Metric.isClosed_closedBall) ?_
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
      (hKmeas m _ Metric.isClosed_closedBall).compl
  have happrox_meas : ∀ m, Measurable (approx m) := by
    intro m U _
    have heq : approx m ⁻¹' U = ⋃ k : {k : ℕ // q k ∈ U}, {w : Euc d | idxSeq m w = k.1} := by
      ext w
      simp only [mem_preimage, approx, mem_iUnion, mem_ofPred_eq, Subtype.exists]
      exact ⟨fun h => ⟨idxSeq m w, h, rfl⟩, fun ⟨k, hkU, hkEq⟩ => hkEq ▸ hkU⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k => hidx_meas m k.1
  have hKanti : ∀ {m k : ℕ} {w : Euc d}, m ≤ k → selK A q k w ⊆ selK A q m w := by
    intro m k w hmk
    induction k with
    | zero =>
      obtain rfl := Nat.le_zero.mp hmk
      exact Subset.rfl
    | succ k ih =>
      rcases hmk.eq_or_lt with rfl | hlt
      · exact Subset.rfl
      · have hk1 : selK A q (k + 1) w ⊆ selK A q k w := by
          change selStep q k (selK A q k w) ⊆ _
          simp only [selStep, dif_pos (hKhas k w)]
          exact inter_subset_left
        exact hk1.trans (ih (Nat.lt_succ_iff.mp hlt))
  have happrox_ball : ∀ m w, ∃ a ∈ selK A q (m + 1) w, dist a (approx m w) ≤ 1 / (m + 1 : ℝ) := by
    intro m w
    obtain ⟨a, ha⟩ := (hKprops (m + 1) w).1
    refine ⟨a, ha, ?_⟩
    have ha' : a ∈ selK A q m w ∩ Metric.closedBall (approx m w) (1 / (m + 1 : ℝ)) := by
      change a ∈ selStep q m (selK A q m w) at ha
      simp only [selStep, dif_pos (hKhas m w)] at ha
      exact ha
    exact Metric.mem_closedBall.mp ha'.2
  have hcauchy : ∀ w, CauchySeq (fun m => approx m w) := by
    intro w
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
    refine ⟨N, fun m hm k hk => ?_⟩
    wlog hle : m ≤ k generalizing m k with H
    · rw [dist_comm]
      exact H k hk m hm (le_of_not_ge hle)
    obtain ⟨a, haK, haDist⟩ := happrox_ball k w
    have haKm : a ∈ selK A q (m + 1) w := hKanti (Nat.succ_le_succ hle) haK
    have haKm' : a ∈ selK A q m w ∩ Metric.closedBall (approx m w) (1 / (m + 1 : ℝ)) := by
      change a ∈ selStep q m (selK A q m w) at haKm
      simp only [selStep, dif_pos (hKhas m w)] at haKm
      exact haKm
    have d1 : dist (approx m w) a ≤ 1 / (m + 1 : ℝ) :=
      dist_comm a (approx m w) ▸ Metric.mem_closedBall.mp haKm'.2
    have d2 : dist a (approx k w) ≤ 1 / (k + 1 : ℝ) := haDist
    have d2' : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hle)
    have d1' : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    calc
      dist (approx m w) (approx k w) ≤ dist (approx m w) a + dist a (approx k w) :=
        dist_triangle _ _ _
      _ ≤ 1 / (m + 1 : ℝ) + 1 / (k + 1 : ℝ) := add_le_add d1 d2
      _ ≤ 1 / (N + 1 : ℝ) + 1 / (N + 1 : ℝ) := add_le_add d1' (d2'.trans d1')
      _ < ε / 2 + ε / 2 := add_lt_add hN hN
      _ = ε := add_halves ε
  let g : Euc d → Euc d := fun w => limUnder atTop (fun m => approx m w)
  have htend : ∀ w, Tendsto (fun m => approx m w) atTop (𝓝 (g w)) := fun w =>
    (hcauchy w).tendsto_limUnder
  refine ⟨g, measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr htend), ?_, ?_⟩
  · intro w
    exact hA.isClosed.mem_of_tendsto (htend w) (Eventually.of_forall fun m => hqA (idxSeq m w))
  · intro w a haA
    have ha_tend : Tendsto (fun m => (hKprops (m + 1) w).1.some) atTop (𝓝 (g w)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (htend w) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨max N₁ N₂, fun m hm => ?_⟩
      have hm_mem := (hKprops (m + 1) w).1.some_mem
      have hm' : (hKprops (m + 1) w).1.some ∈
          selK A q m w ∩ Metric.closedBall (approx m w) (1 / (m + 1 : ℝ)) := by
        change _ ∈ selStep q m (selK A q m w) at hm_mem
        simp only [selStep, dif_pos (hKhas m w)] at hm_mem
        exact hm_mem
      have d1 : dist ((hKprops (m + 1) w).1.some) (approx m w) < ε / 2 :=
        (Metric.mem_closedBall.mp hm'.2).trans_lt
          ((one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ (le_of_max_le_right hm))).trans_lt hN₂)
      have d2 : dist (approx m w) (g w) < ε / 2 := hN₁ m (le_of_max_le_left hm)
      calc
        dist ((hKprops (m + 1) w).1.some) (g w)
            ≤ dist ((hKprops (m + 1) w).1.some) (approx m w) + dist (approx m w) (g w) :=
          dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add d1 d2
        _ = ε := add_halves ε
    have hK0_closed : IsClosed (selK A q 0 w) :=
      hA.isClosed.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    have hgK0 : g w ∈ selK A q 0 w := hK0_closed.mem_of_tendsto ha_tend
      (Eventually.of_forall fun m => hKanti (Nat.zero_le (m + 1)) (hKprops (m + 1) w).1.some_mem)
    obtain ⟨b, hbA, hbEq, hbMin⟩ := sInf_inner_eq hA hAne w
    have hgEq : inner ℝ (g w) w = inner ℝ b w := hgK0.2.trans hbEq
    rw [hgEq]
    exact hbMin a haA

private lemma exists_measurable_max_selector {d : ℕ} {A : Set (Euc d)}
    (hA : IsCompact A) (hAne : A.Nonempty) :
    ∃ g : Euc d → Euc d, Measurable g ∧ (∀ w, g w ∈ A) ∧
      ∀ w, ∀ a ∈ A, inner ℝ a w ≤ inner ℝ (g w) w := by
  obtain ⟨gMin, hgMin_m, hgMin_A, hgMin_le⟩ := exists_measurable_min_selector hA hAne
  refine ⟨fun w => gMin (-w), hgMin_m.comp measurable_neg, fun w => hgMin_A (-w), fun w a ha => ?_⟩
  have h := hgMin_le (-w) a ha
  simpa only [inner_neg_right, neg_le_neg_iff] using h

end Selector

section AtomsAndSierpinski

private def IsMeasureAtom {X : Type*} [MeasurableSpace X] (P : Measure X) (E : Set X) : Prop :=
  MeasurableSet E ∧ 0 < P E ∧ ∀ B, MeasurableSet B → P (E ∩ B) = 0 ∨ P (E \ B) = 0

private lemma measurable_real_const_ae_on_atom {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] {E : Set X} (hE : IsMeasureAtom P E)
    {h : X → ℝ} (hh : Measurable h) :
    ∃ c : ℝ, ∀ᵐ x ∂(P.restrict E), h x = c := by
  let S (t : ℝ) : Set X := {x ∈ E | h x ≤ t}
  have hS_meas : ∀ t, MeasurableSet (S t) := fun t => hE.1.inter (hh measurableSet_Iic)
  let T : Set ℝ := {t : ℝ | P (E \ S t) = 0}
  have hS_inter : ∀ t, E ∩ {x | h x ≤ t} = S t := fun _ => rfl
  have hS_diff : ∀ t, E \ S t = E \ {x | h x ≤ t} := by
    intro t; ext x; simp [S]
  have hT_ne : T.Nonempty := by
    have htend : Tendsto (fun k : ℕ => P (E \ S (k : ℝ))) atTop
        (𝓝 (P (⋂ k : ℕ, (E \ S (k : ℝ))))) := by
      refine tendsto_measure_iInter_atTop (fun k => (hE.1.diff (hS_meas k)).nullMeasurableSet)
        (fun i j hij => by
          intro x hx
          exact ⟨hx.1, fun hxS => hx.2 ⟨hxS.1, hxS.2.trans (Nat.cast_le.mpr hij)⟩⟩)
        ⟨0, measure_ne_top P _⟩
    have hinter : (⋂ k : ℕ, (E \ S (k : ℝ))) = ∅ := by
      ext x
      simp only [S, mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
      intro hxAll
      obtain ⟨k, hk⟩ := exists_nat_ge (h x)
      exact (hxAll k).2 ⟨(hxAll k).1, hk⟩
    rw [hinter, measure_empty] at htend
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.mp htend) (P E / 2)
      (ENNReal.div_pos hE.2.1.ne' (by norm_num))
    refine ⟨(k : ℝ), ?_⟩
    rcases hE.2.2 {x | h x ≤ (k : ℝ)} (hh measurableSet_Iic) with h0 | h0
    · rw [hS_inter] at h0
      have hPE : P E = P (E \ S (k : ℝ)) := by
        have hsplit := measure_inter_add_sdiff (μ := P) E (hS_meas k)
        have hEq : E ∩ S k = S k := inter_eq_right.mpr (fun _ hx => hx.1)
        rw [hEq, h0, zero_add] at hsplit
        exact hsplit.symm
      have hlt_PE : P (E \ S (k : ℝ)) < P E :=
        (hk k le_rfl).trans_lt (ENNReal.half_lt_self hE.2.1.ne' (measure_ne_top P E))
      exact False.elim (hlt_PE.ne hPE.symm)
    · rw [← hS_diff] at h0
      exact h0
  have hT_bdd : BddBelow T := by
    have htend : Tendsto (fun k : ℕ => P (S (-(k : ℝ)))) atTop
        (𝓝 (P (⋂ k : ℕ, S (-(k : ℝ))))) := by
      refine tendsto_measure_iInter_atTop (fun k => (hS_meas _).nullMeasurableSet)
        (fun i j hij => by
          intro x hx
          exact ⟨hx.1, hx.2.trans (neg_le_neg (Nat.cast_le.mpr hij))⟩)
        ⟨0, measure_ne_top P _⟩
    have hinter : (⋂ k : ℕ, S (-(k : ℝ))) = ∅ := by
      ext x
      simp only [S, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hxAll
      obtain ⟨k, hk⟩ := exists_nat_ge (-h x + 1)
      have hle : h x ≤ -(k : ℝ) := (hxAll k).2
      linarith
    rw [hinter, measure_empty] at htend
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.mp htend) (P E / 2)
      (ENNReal.div_pos hE.2.1.ne' (by norm_num))
    refine ⟨-(k : ℝ), fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have hSub : E \ S (-(k : ℝ)) ⊆ E \ S t := fun x hx =>
      ⟨hx.1, fun hxS => hx.2 ⟨hxS.1, hxS.2.trans hlt.le⟩⟩
    have h0 : P (E \ S (-(k : ℝ))) = 0 := le_antisymm ((measure_mono hSub).trans ht.le) zero_le
    have hsplit := measure_inter_add_sdiff (μ := P) E (hS_meas (-(k : ℝ)))
    have hEq : E ∩ S (-(k : ℝ)) = S (-(k : ℝ)) := inter_eq_right.mpr (fun _ hx => hx.1)
    rw [hEq, h0, add_zero] at hsplit
    have hlt_PE : P (S (-(k : ℝ))) < P E :=
      (hk k le_rfl).trans_lt (ENNReal.half_lt_self hE.2.1.ne' (measure_ne_top P E))
    exact hlt_PE.ne hsplit
  set c := sInf T
  refine ⟨c, ?_⟩
  rw [ae_restrict_iff' hE.1]
  have hup : ∀ n : ℕ, P (E \ S (c + 1 / (n + 1 : ℝ))) = 0 := by
    intro n
    obtain ⟨t, htT, hlt⟩ := Real.lt_sInf_add_pos hT_ne (by positivity : 0 < 1 / (n + 1 : ℝ))
    have hsub : E \ S (c + 1 / (n + 1 : ℝ)) ⊆ E \ S t := fun x hx =>
      ⟨hx.1, fun hxS => hx.2 ⟨hxS.1, hxS.2.trans hlt.le⟩⟩
    exact le_antisymm ((measure_mono hsub).trans htT.le) zero_le
  have hdn : ∀ n : ℕ, P (S (c - 1 / (n + 1 : ℝ))) = 0 := by
    intro n
    have hnot : c - 1 / (n + 1 : ℝ) ∉ T := fun hmem => by
      have := csInf_le hT_bdd hmem
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    rcases hE.2.2 {x | h x ≤ c - 1 / (n + 1 : ℝ)} (hh measurableSet_Iic) with h0 | h0
    · exact h0
    · rw [← hS_diff] at h0; exact absurd h0 hnot
  have hnull : P {x ∈ E | h x ≠ c} = 0 := by
    have hsub : {x ∈ E | h x ≠ c} ⊆
        (⋃ n : ℕ, E \ S (c + 1 / (n + 1 : ℝ))) ∪ ⋃ n : ℕ, S (c - 1 / (n + 1 : ℝ)) := by
      intro x ⟨hxE, hxne⟩
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        right
        exact mem_iUnion.mpr ⟨n, hxE, by linarith⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        left
        refine mem_iUnion.mpr ⟨n, hxE, fun hxS => ?_⟩
        linarith [hxS.2]
    refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
    have h1 : P (⋃ n : ℕ, E \ S (c + 1 / (n + 1 : ℝ))) = 0 := by
      simpa using measure_iUnion_null hup
    have h2 : P (⋃ n : ℕ, S (c - 1 / (n + 1 : ℝ))) = 0 := by
      simpa using measure_iUnion_null hdn
    rw [h1, h2, add_zero]
  have hfilter : {x | ¬ (x ∈ E → h x = c)} = {x ∈ E | h x ≠ c} := by
    ext x; simp
  rw [ae_iff, hfilter]
  exact hnull

private lemma aestronglyMeasurable_euc_const_ae_on_atom {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] {E : Set X} (hE : IsMeasureAtom P E)
    {d : ℕ} {f : X → Euc d} (hf : AEStronglyMeasurable f P) :
    ∃ c : Euc d, ∀ᵐ x ∂(P.restrict E), f x = c := by
  let f' := hf.mk f
  have hf'_meas : Measurable f' := hf.stronglyMeasurable_mk.measurable
  have hfa : f =ᵐ[P.restrict E] f' := ae_restrict_of_ae hf.ae_eq_mk
  have hcoord : ∀ i : Fin d, ∃ c_i : ℝ, ∀ᵐ x ∂(P.restrict E), (f' x).ofLp i = c_i := by
    intro i
    exact measurable_real_const_ae_on_atom P hE
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp hf'_meas)
  choose c hc using hcoord
  refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm c, ?_⟩
  have hc_all : ∀ᵐ x ∂(P.restrict E), f' x = (EuclideanSpace.equiv (Fin d) ℝ).symm c := by
    filter_upwards [ae_all_iff.mpr hc] with x hx
    ext i
    exact hx i
  exact hfa.trans hc_all

private lemma aestronglyMeasurable_const_mem_of_range {X : Type*} [MeasurableSpace X]
    (P : Measure X) {E : Set X} (hE : IsMeasureAtom P E) {d : ℕ}
    {A : Set (Euc d)} {f : X → Euc d} (hfA : ∀ x, f x ∈ A)
    {c : Euc d} (hc : ∀ᵐ x ∂(P.restrict E), f x = c) : c ∈ A := by
  have : NeZero (P.restrict E) := ⟨fun h => hE.2.1.ne' <| by
    have := congrArg (fun m : Measure X => m univ) h
    simpa [Measure.restrict_apply_univ] using this⟩
  obtain ⟨x, hfx⟩ := hc.exists
  exact hfx ▸ hfA x

private lemma atomStep_aux {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] (used : Set X)
    (h : ∃ B : Set X, MeasurableSet B ∧ B ⊆ usedᶜ ∧ IsMeasureAtom P B) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ usedᶜ ∧ IsMeasureAtom P B ∧
      sSup ((fun C : Set X => P C) '' {C : Set X | MeasurableSet C ∧ C ⊆ usedᶜ ∧ IsMeasureAtom P C}) ≤
        2 * P B := by
  let U : Set (Set X) := {C : Set X | MeasurableSet C ∧ C ⊆ usedᶜ ∧ IsMeasureAtom P C}
  let S : Set ENNReal := (fun C : Set X => P C) '' U
  obtain ⟨B₀, hB₀m, hB₀sub, hB₀at⟩ := h
  have hM0 : 0 < sSup S := hB₀at.2.1.trans_le (le_sSup ⟨B₀, ⟨hB₀m, hB₀sub, hB₀at⟩, rfl⟩)
  have hMtop : sSup S ≠ ⊤ := by
    have hle : sSup S ≤ P univ := sSup_le fun r ⟨C, _, hr⟩ => hr ▸ measure_mono (subset_univ C)
    exact (hle.trans_lt (measure_lt_top P univ)).ne
  obtain ⟨r, ⟨B, hBU, rfl⟩, hlt⟩ := lt_sSup_iff.mp (ENNReal.half_lt_self hM0.ne' hMtop)
  refine ⟨B, hBU.1, hBU.2.1, hBU.2.2, ?_⟩
  calc
    sSup S = 2 * (sSup S / 2) := (ENNReal.mul_div_cancel' (by norm_num) (by norm_num)).symm
    _ ≤ 2 * P B := mul_le_mul_of_nonneg_left hlt.le zero_le

open Classical in
private noncomputable def atomStep {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] (used : Set X) : Set X :=
  if h : ∃ B : Set X, MeasurableSet B ∧ B ⊆ usedᶜ ∧ IsMeasureAtom P B then
    Classical.choose (atomStep_aux P used h)
  else ∅

private noncomputable def atomPair {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] : ℕ → Set X × Set X
  | 0 => let e := atomStep P ∅; (e, e)
  | n + 1 => let prev := (atomPair P n).2; let e := atomStep P prev; (e, prev ∪ e)

private lemma exists_atom_decomposition {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] :
    ∃ E : ℕ → Set X,
      (∀ n, MeasurableSet (E n)) ∧
      Pairwise (Function.onFun Disjoint E) ∧
      (∀ n, E n = ∅ ∨ IsMeasureAtom P (E n)) ∧
      (∀ B, MeasurableSet B → B ⊆ (⋃ n, E n)ᶜ → ¬ IsMeasureAtom P B) := by
  let E : ℕ → Set X := fun n => (atomPair P n).1
  let U : ℕ → Set X := fun n => (atomPair P n).2
  have hprops : ∀ n, MeasurableSet (E n) ∧ MeasurableSet (U n) ∧
      (E n = ∅ ∨ IsMeasureAtom P (E n)) ∧ U n = ⋃ i ≤ n, E i := by
    intro n
    induction n with
    | zero =>
      simp only [E, U, atomPair, atomStep]
      split_ifs with h
      · have hs := Classical.choose_spec (atomStep_aux P ∅ h)
        refine ⟨hs.1, hs.1, Or.inr hs.2.2.1, ?_⟩
        ext x; simp [atomPair, atomStep, dif_pos h]
      · refine ⟨MeasurableSet.empty, MeasurableSet.empty, Or.inl rfl, ?_⟩
        ext x; simp [atomPair, atomStep, dif_neg h]
    | succ n ih =>
      obtain ⟨_, hUm, _, hUeq⟩ := ih
      have hEm : MeasurableSet (E (n + 1)) ∧ (E (n + 1) = ∅ ∨ IsMeasureAtom P (E (n + 1))) := by
        simp only [E, atomPair, atomStep]
        split_ifs with h
        · have hs := Classical.choose_spec (atomStep_aux P (U n) h)
          exact ⟨hs.1, Or.inr hs.2.2.1⟩
        · exact ⟨MeasurableSet.empty, Or.inl rfl⟩
      refine ⟨hEm.1, hUm.union hEm.1, hEm.2, ?_⟩
      change U n ∪ E (n + 1) = ⋃ i ≤ n + 1, E i
      rw [hUeq]
      ext x
      simp only [mem_union, mem_iUnion, Nat.le_succ_iff]
      constructor
      · rintro (⟨i, hi, hxi⟩ | hx)
        · exact ⟨i, Or.inl hi, hxi⟩
        · exact ⟨n + 1, Or.inr rfl, hx⟩
      · rintro ⟨i, hi | rfl, hxi⟩
        · exact Or.inl ⟨i, hi, hxi⟩
        · exact Or.inr hxi
  have hsub_compl : ∀ n, E (n + 1) ⊆ (U n)ᶜ := by
    intro n
    simp only [E, U, atomPair, atomStep]
    split_ifs with h
    · exact (Classical.choose_spec (atomStep_aux P (atomPair P n).2 h)).2.1
    · exact empty_subset _
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n with H
    · exact (H hmn.symm (hmn.lt_or_gt.resolve_left hlt)).symm
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk]
    have hsub1 : E ((m + k) + 1) ⊆ (U (m + k))ᶜ := hsub_compl (m + k)
    have hsub2 : E m ⊆ U (m + k) := by
      rw [(hprops (m + k)).2.2.2]
      exact subset_biUnion_of_mem (u := E) (by omega : m ≤ m + k)
    exact disjoint_left.mpr fun x hxm hxn => (hsub1 hxn) (hsub2 hxm)
  refine ⟨E, fun n => (hprops n).1, hdisj, fun n => (hprops n).2.2.1, ?_⟩
  intro B hBm hBsub hBat
  have hsum : Summable (fun n => (P (E n)).toReal) := by
    have hne : ∑' n, P (E n) ≠ ⊤ := by
      rw [← measure_iUnion hdisj (fun n => (hprops n).1)]
      exact (measure_lt_top P _).ne
    exact ENNReal.summable_toReal hne
  have htend : Tendsto (fun n => (P (E n)).toReal) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hge : ∀ n, (P B).toReal ≤ 2 * (P (E (n + 1))).toReal := by
    intro n
    have hBU : B ⊆ (U n)ᶜ := by
      intro x hxB hxU
      have hUsub : U n ⊆ ⋃ m, E m := by
        rw [(hprops n).2.2.2]
        exact iUnion₂_subset fun i _ => subset_iUnion E i
      exact hBsub hxB (hUsub hxU)
    have hex : ∃ C : Set X, MeasurableSet C ∧ C ⊆ (U n)ᶜ ∧ IsMeasureAtom P C :=
      ⟨B, hBm, hBU, hBat⟩
    have hspec := Classical.choose_spec (atomStep_aux P (U n) hex)
    have hEeq : E (n + 1) = Classical.choose (atomStep_aux P (U n) hex) := by
      change atomStep P (U n) = _
      rw [atomStep, dif_pos hex]
    have hPB_le : P B ≤ 2 * P (E (n + 1)) := by
      rw [hEeq]
      have hmem : P B ∈ (fun C : Set X => P C) ''
          {C : Set X | MeasurableSet C ∧ C ⊆ (U n)ᶜ ∧ IsMeasureAtom P C} :=
        ⟨B, ⟨hBm, hBU, hBat⟩, rfl⟩
      exact (le_sSup hmem).trans hspec.2.2.2
    have hPB_real := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top P _)) hPB_le
    simpa [ENNReal.toReal_mul] using hPB_real
  have hPB0 : 0 < (P B).toReal :=
    ENNReal.toReal_pos hBat.2.1.ne' (measure_ne_top P B)
  have htend2 : Tendsto (fun n => 2 * (P (E (n + 1))).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (htend.comp (tendsto_add_atTop_nat 1))
  have hle0 : (P B).toReal ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend2
    (Eventually.of_forall hge)
  linarith

private lemma atom_halving {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {R0 : Set X} (hNoAtom : ∀ B, MeasurableSet B → B ⊆ R0 → 0 < ν B →
      ∃ C ⊆ B, MeasurableSet C ∧ 0 < ν C ∧ ν C < ν B)
    {B : Set X} (hBm : MeasurableSet B) (hBR : B ⊆ R0) (hB0 : 0 < ν B) :
    ∀ k : ℕ, ∃ C ⊆ B, MeasurableSet C ∧ 0 < ν C ∧ (ν C).toReal ≤ (ν B).toReal / 2 ^ k := by
  intro k
  induction k with
  | zero =>
    exact ⟨B, Subset.rfl, hBm, hB0, by simp⟩
  | succ k ih =>
    obtain ⟨C, hCB, hCm, hC0, hCreal⟩ := ih
    obtain ⟨D, hDC, hDm, hD0, hDlt⟩ := hNoAtom C hCm (hCB.trans hBR) hC0
    have hsplit : (ν D).toReal + (ν (C \ D)).toReal = (ν C).toReal := by
      have hm := measure_inter_add_sdiff (μ := ν) C hDm
      rw [inter_eq_right.mpr hDC] at hm
      have hm' := congrArg ENNReal.toReal hm
      rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at hm'
    have hCD0 : 0 < ν (C \ D) := by
      by_contra hle
      have h0 : ν (C \ D) = 0 := le_antisymm (not_lt.mp hle) zero_le
      have hm := measure_inter_add_sdiff (μ := ν) C hDm
      rw [inter_eq_right.mpr hDC, h0, add_zero] at hm
      exact hDlt.ne hm
    by_cases hhalf : (ν D).toReal ≤ (ν C).toReal / 2
    · refine ⟨D, hDC.trans hCB, hDm, hD0, ?_⟩
      calc
        (ν D).toReal ≤ (ν C).toReal / 2 := hhalf
        _ ≤ ((ν B).toReal / 2 ^ k) / 2 := div_le_div_of_nonneg_right hCreal (by positivity)
        _ = (ν B).toReal / 2 ^ (k + 1) := by ring
    · refine ⟨C \ D, sdiff_subset.trans hCB, hCm.diff hDm, hCD0, ?_⟩
      have hCDhalf : (ν (C \ D)).toReal ≤ (ν C).toReal / 2 := by linarith
      calc
        (ν (C \ D)).toReal ≤ (ν C).toReal / 2 := hCDhalf
        _ ≤ ((ν B).toReal / 2 ^ k) / 2 := div_le_div_of_nonneg_right hCreal (by positivity)
        _ = (ν B).toReal / 2 ^ (k + 1) := by ring

private lemma atom_halving_le {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {R0 : Set X} (hNoAtom : ∀ B, MeasurableSet B → B ⊆ R0 → 0 < ν B →
      ∃ C ⊆ B, MeasurableSet C ∧ 0 < ν C ∧ ν C < ν B)
    {B : Set X} (hBm : MeasurableSet B) (hBR : B ⊆ R0) (hB0 : 0 < ν B)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ C ⊆ B, MeasurableSet C ∧ 0 < ν C ∧ ν C ≤ ε := by
  by_cases htop : ε = ⊤
  · exact ⟨B, Subset.rfl, hBm, hB0, htop ▸ le_top⟩
  have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  have htend : Tendsto (fun k : ℕ => (ν B).toReal / 2 ^ k) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, one_div, inv_pow] using (tendsto_const_nhds (x := (ν B).toReal)).mul hpow
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend ε.toReal hε0
  obtain ⟨C, hCB, hCm, hC0, hCreal⟩ := atom_halving ν hNoAtom hBm hBR hB0 k
  refine ⟨C, hCB, hCm, hC0, ?_⟩
  have hle_real : (ν C).toReal ≤ ε.toReal := by
    have hdk := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdk
    exact hCreal.trans hdk.le
  exact (ENNReal.toReal_le_toReal (measure_ne_top ν C) htop).mp hle_real

private lemma sierpStep_aux {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (R0 : Set X) (target : ENNReal) (prev : Set X)
    (h : ∃ C : Set X, MeasurableSet C ∧ C ⊆ R0 \ prev ∧ 0 < ν C ∧ ν C ≤ target - ν prev) :
    ∃ C : Set X, MeasurableSet C ∧ C ⊆ R0 \ prev ∧ 0 < ν C ∧ ν C ≤ target - ν prev ∧
      sSup ((fun D : Set X => ν D) ''
        {D : Set X | MeasurableSet D ∧ D ⊆ R0 \ prev ∧ 0 < ν D ∧ ν D ≤ target - ν prev}) ≤
        2 * ν C := by
  let U := {D : Set X | MeasurableSet D ∧ D ⊆ R0 \ prev ∧ 0 < ν D ∧ ν D ≤ target - ν prev}
  let S := (fun D : Set X => ν D) '' U
  obtain ⟨C₀, hC₀m, hC₀sub, hC₀0, hC₀le⟩ := h
  have hM0 : 0 < sSup S := hC₀0.trans_le (le_sSup ⟨C₀, ⟨hC₀m, hC₀sub, hC₀0, hC₀le⟩, rfl⟩)
  have hMtop : sSup S ≠ ⊤ := by
    have hle : sSup S ≤ ν univ := sSup_le fun r ⟨D, _, hr⟩ => hr ▸ measure_mono (subset_univ D)
    exact (hle.trans_lt (measure_lt_top ν univ)).ne
  obtain ⟨r, ⟨C, hCU, rfl⟩, hlt⟩ := lt_sSup_iff.mp (ENNReal.half_lt_self hM0.ne' hMtop)
  refine ⟨C, hCU.1, hCU.2.1, hCU.2.2.1, hCU.2.2.2, ?_⟩
  calc
    sSup S = 2 * (sSup S / 2) := (ENNReal.mul_div_cancel' (by norm_num) (by norm_num)).symm
    _ ≤ 2 * ν C := mul_le_mul_of_nonneg_left hlt.le zero_le

open Classical in
private noncomputable def sierpStep {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (R0 : Set X) (target : ENNReal) (prev : Set X) : Set X :=
  if h : ∃ C : Set X, MeasurableSet C ∧ C ⊆ R0 \ prev ∧ 0 < ν C ∧ ν C ≤ target - ν prev then
    Classical.choose (sierpStep_aux ν R0 target prev h)
  else ∅

private noncomputable def sierpPair {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (R0 : Set X) (target : ENNReal) :
    ℕ → Set X × Set X
  | 0 => let e := sierpStep ν R0 target ∅; (e, e)
  | n + 1 => let prev := (sierpPair ν R0 target n).2; let e := sierpStep ν R0 target prev; (e, prev ∪ e)

private lemma sierpinski_exists_measure_eq {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {R0 : Set X} (hR0m : MeasurableSet R0)
    (hNoAtom : ∀ B, MeasurableSet B → B ⊆ R0 → 0 < ν B →
      ∃ C ⊆ B, MeasurableSet C ∧ 0 < ν C ∧ ν C < ν B)
    {target : ENNReal} (htarget : target ≤ ν R0) :
    ∃ E ⊆ R0, MeasurableSet E ∧ ν E = target := by
  let A : ℕ → Set X := fun n => (sierpPair ν R0 target n).1
  let U : ℕ → Set X := fun n => (sierpPair ν R0 target n).2
  have hprops : ∀ n, MeasurableSet (A n) ∧ MeasurableSet (U n) ∧
      A n ⊆ R0 ∧ U n ⊆ R0 ∧ U n = ⋃ i ≤ n, A i ∧ ν (U n) ≤ target := by
    intro n
    induction n with
    | zero =>
      simp only [A, U, sierpPair, sierpStep]
      split_ifs with h
      · have hs := Classical.choose_spec (sierpStep_aux ν R0 target ∅ h)
        have hle : ν (Classical.choose (sierpStep_aux ν R0 target ∅ h)) ≤ target := by
          simpa using hs.2.2.2.1
        refine ⟨hs.1, hs.1, hs.2.1.trans sdiff_subset, hs.2.1.trans sdiff_subset, ?_, hle⟩
        ext x; simp [sierpPair, sierpStep, dif_pos h]
      · refine ⟨MeasurableSet.empty, MeasurableSet.empty, empty_subset _, empty_subset _, ?_, ?_⟩
        · ext x; simp [sierpPair, sierpStep, dif_neg h]
        · simp
    | succ n ih =>
      obtain ⟨_, hUm, _, hUR0, hUeq, hUle⟩ := ih
      have hstep : MeasurableSet (A (n + 1)) ∧ A (n + 1) ⊆ R0 \ U n ∧
          ν (A (n + 1)) ≤ target - ν (U n) := by
        simp only [A, U, sierpPair, sierpStep]
        split_ifs with h
        · have hs := Classical.choose_spec (sierpStep_aux ν R0 target (U n) h)
          exact ⟨hs.1, hs.2.1, hs.2.2.2.1⟩
        · exact ⟨MeasurableSet.empty, empty_subset _, by simp⟩
      have hdisj_step : Disjoint (U n) (A (n + 1)) := disjoint_right.mpr fun x hx => (hstep.2.1 hx).2
      have hU_meas_add : ν (U n ∪ A (n + 1)) = ν (U n) + ν (A (n + 1)) :=
        measure_union hdisj_step hstep.1
      have hU_le_next : ν (U (n + 1)) ≤ target := by
        change ν (U n ∪ A (n + 1)) ≤ target
        rw [hU_meas_add]
        calc
          ν (U n) + ν (A (n + 1)) ≤ ν (U n) + (target - ν (U n)) := by gcongr; exact hstep.2.2
          _ = target := add_tsub_cancel_of_le hUle
      refine ⟨hstep.1, hUm.union hstep.1, hstep.2.1.trans sdiff_subset,
        union_subset hUR0 (hstep.2.1.trans sdiff_subset), ?_, hU_le_next⟩
      change U n ∪ A (n + 1) = ⋃ i ≤ n + 1, A i
      rw [hUeq]
      ext x
      simp only [mem_union, mem_iUnion, Nat.le_succ_iff]
      constructor
      · rintro (⟨i, hi, hxi⟩ | hx)
        · exact ⟨i, Or.inl hi, hxi⟩
        · exact ⟨n + 1, Or.inr rfl, hx⟩
      · rintro ⟨i, hi | rfl, hxi⟩
        · exact Or.inl ⟨i, hi, hxi⟩
        · exact Or.inr hxi
  have hsub_compl : ∀ n, A (n + 1) ⊆ R0 \ U n := by
    intro n
    simp only [A, U, sierpPair, sierpStep]
    split_ifs with h
    · exact (Classical.choose_spec (sierpStep_aux ν R0 target (U n) h)).2.1
    · exact empty_subset _
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n with H
    · exact (H hmn.symm (hmn.lt_or_gt.resolve_left hlt)).symm
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk]
    have h1 := hsub_compl (m + k)
    have h2 : A m ⊆ U (m + k) := by
      rw [(hprops (m + k)).2.2.2.2.1]
      exact subset_biUnion_of_mem (u := A) (by omega : m ≤ m + k)
    exact disjoint_left.mpr fun x hxm hxn => (h1 hxn).2 (h2 hxm)
  let E := ⋃ n, A n
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun n => (hprops n).1
  have hER0 : E ⊆ R0 := iUnion_subset fun n => (hprops n).2.2.1
  have hEle : ν E ≤ target := by
    have hmono : Monotone U := fun i j hij => by
      rw [(hprops i).2.2.2.2.1, (hprops j).2.2.2.2.1]
      exact iUnion₂_subset fun k hk => subset_biUnion_of_mem (u := A) (hk.trans hij)
    have hEeqU : E = ⋃ n, U n := by
      ext x
      simp only [E, mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [(hprops n).2.2.2.2.1]
        exact mem_biUnion (le_refl n) hn
      · rintro ⟨n, hn⟩
        rw [(hprops n).2.2.2.2.1] at hn
        obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hn
        exact ⟨i, hxi⟩
    rw [hEeqU, hmono.measure_iUnion]
    exact iSup_le fun n => (hprops n).2.2.2.2.2
  refine ⟨E, hER0, hEm, le_antisymm hEle ?_⟩
  by_contra hlt
  push Not at hlt
  have hdiff_pos : 0 < ν (R0 \ E) := by
    rw [measure_sdiff hER0 hEm.nullMeasurableSet (measure_ne_top ν E)]
    exact tsub_pos_of_lt (hlt.trans_le htarget)
  have hrem_pos : 0 < target - ν E := tsub_pos_of_lt hlt
  obtain ⟨C, hCR, hCm, hC0, hCle⟩ :=
    atom_halving_le ν hNoAtom (hR0m.diff hEm) sdiff_subset hdiff_pos hrem_pos
  have hsum : Summable (fun n => (ν (A n)).toReal) := by
    have hne : ∑' n, ν (A n) ≠ ⊤ := by
      rw [← measure_iUnion hdisj fun n => (hprops n).1]
      exact (measure_lt_top ν _).ne
    exact ENNReal.summable_toReal hne
  have htend : Tendsto (fun n => (ν (A n)).toReal) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hge : ∀ n, (ν C).toReal ≤ 2 * (ν (A (n + 1))).toReal := by
    intro n
    have hUsubE : U n ⊆ E := by
      rw [(hprops n).2.2.2.2.1]
      exact iUnion₂_subset fun i _ => subset_iUnion A i
    have hCU : C ⊆ R0 \ U n := fun x hx => ⟨(hCR hx).1, fun hxU => (hCR hx).2 (hUsubE hxU)⟩
    have hCle_n : ν C ≤ target - ν (U n) := by
      refine hCle.trans (tsub_le_tsub_left (measure_mono hUsubE) target)
    have hex : ∃ D : Set X, MeasurableSet D ∧ D ⊆ R0 \ U n ∧ 0 < ν D ∧ ν D ≤ target - ν (U n) :=
      ⟨C, hCm, hCU, hC0, hCle_n⟩
    have hspec := Classical.choose_spec (sierpStep_aux ν R0 target (U n) hex)
    have hAeq : A (n + 1) = Classical.choose (sierpStep_aux ν R0 target (U n) hex) := by
      change sierpStep ν R0 target (U n) = _
      rw [sierpStep, dif_pos hex]
    have hle_enn : ν C ≤ 2 * ν (A (n + 1)) := by
      rw [hAeq]
      have hmem : ν C ∈ (fun D : Set X => ν D) ''
          {D : Set X | MeasurableSet D ∧ D ⊆ R0 \ U n ∧ 0 < ν D ∧ ν D ≤ target - ν (U n)} :=
        ⟨C, ⟨hCm, hCU, hC0, hCle_n⟩, rfl⟩
      exact (le_sSup hmem).trans hspec.2.2.2.2
    have hle_r := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top ν _)) hle_enn
    simpa [ENNReal.toReal_mul] using hle_r
  have hC0_real : 0 < (ν C).toReal := ENNReal.toReal_pos hC0.ne' (measure_ne_top ν C)
  have htend2 : Tendsto (fun n => 2 * (ν (A (n + 1))).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (htend.comp (tendsto_add_atTop_nat 1))
  have hle0 : (ν C).toReal ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend2
    (Eventually.of_forall hge)
  linarith

end AtomsAndSierpinski

end OMA_mo_421355

open MeasureTheory Set Filter OMA_mo_421355
open scoped Topology Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_421355.main := by
  intro X _ _ _ P _ d A hA v hv
  by_cases hAne : A.Nonempty
  · classical
    obtain ⟨a₀, ha₀A⟩ := hAne
    have hAne : A.Nonempty := ⟨a₀, ha₀A⟩
    let v' : X → Euc d := hv.aestronglyMeasurable.mk v
    have hv'_meas : Measurable v' := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hv_ae : v =ᵐ[P] v' := hv.aestronglyMeasurable.ae_eq_mk
    have hv' : Integrable v' P := hv.congr hv_ae
    obtain ⟨gMin, hgMin_m, hgMin_A, hgMin_le⟩ := exists_measurable_min_selector hA hAne
    obtain ⟨gMax, hgMax_m, hgMax_A, hgMax_ge⟩ := exists_measurable_max_selector hA hAne
    let fMin : X → Euc d := fun x => gMin (v' x)
    let fMax : X → Euc d := fun x => gMax (v' x)
    have hfMin_m : Measurable fMin := hgMin_m.comp hv'_meas
    have hfMax_m : Measurable fMax := hgMax_m.comp hv'_meas
    obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall 0
    set M := max R 0
    have hM0 : 0 ≤ M := le_max_right R 0
    have hbound : ∀ a ∈ A, ‖a‖ ≤ M := fun a ha =>
      (mem_closedBall_zero_iff.mp (hR ha)).trans (le_max_left R 0)
    have hint_of_sel : ∀ {f : X → Euc d}, (∀ x, f x ∈ A) → AEStronglyMeasurable f P →
        Integrable (fun x => inner ℝ (f x) (v' x)) P := by
      intro f hfA hf_ae
      refine Integrable.mono' (hv'.norm.const_mul M)
        ((continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
          (hf_ae.prodMk hv'.aestronglyMeasurable))
        (Eventually.of_forall fun x => ?_)
      calc
        ‖inner ℝ (f x) (v' x)‖ = |inner ℝ (f x) (v' x)| := Real.norm_eq_abs _
        _ ≤ ‖f x‖ * ‖v' x‖ := abs_real_inner_le_norm _ _
        _ ≤ M * ‖v' x‖ := mul_le_mul_of_nonneg_right (hbound (f x) (hfA x)) (norm_nonneg _)
    have hint_eq_v : ∀ {f : X → Euc d}, (∀ x, f x ∈ A) → AEStronglyMeasurable f P →
        (∫ x, inner ℝ (f x) (v x) ∂P) = ∫ x, inner ℝ (f x) (v' x) ∂P := by
      intro f _ _
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with x hx
      rw [hx]
    obtain ⟨E, hEm, hEdisj, hEat, hnoAt⟩ := exists_atom_decomposition P
    let X_a : Set X := ⋃ n, E n
    let X_c : Set X := X_aᶜ
    have hXam : MeasurableSet X_a := MeasurableSet.iUnion hEm
    have hXcm : MeasurableSet X_c := hXam.compl
    have hv_atom_ex : ∀ n : ℕ, ∃ vn : Euc d,
        E n = ∅ ∨ (IsMeasureAtom P (E n) ∧ ∀ᵐ x ∂(P.restrict (E n)), v' x = vn) := by
      intro n
      rcases hEat n with h0 | hat
      · exact ⟨0, Or.inl h0⟩
      · obtain ⟨vn, hvn⟩ := aestronglyMeasurable_euc_const_ae_on_atom P hat hv'.aestronglyMeasurable
        exact ⟨vn, Or.inr ⟨hat, hvn⟩⟩
    choose v_atom hv_atom using hv_atom_ex
    have hv_eq_atom : ∀ n : ℕ, ∀ᵐ x ∂(P.restrict (E n)), v' x = v_atom n := by
      intro n
      rcases hv_atom n with h0 | ⟨_, hvn⟩
      · simp [h0]
      · exact hvn
    have hsum_vnorm : Summable (fun n => (P (E n)).toReal * ‖v_atom n‖) := by
      have hterm : ∀ n, (P (E n)).toReal * ‖v_atom n‖ = ∫ x in E n, ‖v' x‖ ∂P := by
        intro n
        calc
          (P (E n)).toReal * ‖v_atom n‖ = ∫ _ in E n, ‖v_atom n‖ ∂P := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]
          _ = ∫ x in E n, ‖v' x‖ ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [hv_eq_atom n] with x hx
            rw [hx]
      have hfin : ∀ s : Finset ℕ, ∑ n ∈ s, ∫ x in E n, ‖v' x‖ ∂P ≤ ∫ x, ‖v' x‖ ∂P := by
        intro s
        rw [← integral_biUnion_finset s (fun n _ => hEm n)
          (fun m _ n _ hmn => hEdisj hmn) (fun _ _ => hv'.norm.integrableOn)]
        exact setIntegral_le_integral hv'.norm (Eventually.of_forall fun _ => norm_nonneg _)
      have hsum_int : Summable (fun n => ∫ x in E n, ‖v' x‖ ∂P) :=
        summable_of_sum_le (fun n => setIntegral_nonneg (hEm n) fun _ _ => norm_nonneg _) hfin
      simpa only [hterm] using hsum_int
    let atomicVal : (ℕ → ↥A) → ℝ := fun a => ∑' n, (P (E n)).toReal * inner ℝ (a n).1 (v_atom n)
    have hatomic_cont : Continuous atomicVal := by
      refine continuous_tsum (fun n => ?_) (Summable.mul_left M hsum_vnorm) (fun n a => ?_)
      · exact continuous_const.mul ((continuous_subtype_val.comp (continuous_apply n)).inner continuous_const)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        calc
          (P (E n)).toReal * |inner ℝ (a n).1 (v_atom n)|
              ≤ (P (E n)).toReal * (‖(a n).1‖ * ‖v_atom n‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) ENNReal.toReal_nonneg
          _ ≤ (P (E n)).toReal * (M * ‖v_atom n‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hbound (a n).1 (a n).2) (norm_nonneg _))
              ENNReal.toReal_nonneg
          _ = M * ((P (E n)).toReal * ‖v_atom n‖) := by ring
    have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
    have hSa_compact : IsCompact (range atomicVal) := by
      simpa [image_univ] using isCompact_univ.image hatomic_cont
    -- Atomless part
    let hfun : X → ℝ := fun x => inner ℝ (fMax x) (v' x) - inner ℝ (fMin x) (v' x)
    have hh_meas : Measurable hfun :=
      (hfMax_m.inner hv'_meas).sub (hfMin_m.inner hv'_meas)
    have hh_nonneg : ∀ x, 0 ≤ hfun x := fun x =>
      sub_nonneg.mpr (hgMax_ge (v' x) (fMin x) (hgMin_A (v' x)))
    have hh_int : Integrable hfun P :=
      (hint_of_sel (fun x => hgMax_A (v' x)) hfMax_m.aestronglyMeasurable).sub
        (hint_of_sel (fun x => hgMin_A (v' x)) hfMin_m.aestronglyMeasurable)
    let ν : Measure X := (P.restrict X_c).withDensity (fun x => ENNReal.ofReal (hfun x))
    have hν_apply : ∀ {B : Set X}, MeasurableSet B →
        ν B = ENNReal.ofReal (∫ x in B ∩ X_c, hfun x ∂P) := by
      intro B hBm
      rw [withDensity_apply _ hBm, Measure.restrict_restrict hBm]
      exact (ofReal_integral_eq_lintegral_ofReal hh_int.integrableOn
        (Eventually.of_forall hh_nonneg)).symm
    have hν_fin : IsFiniteMeasure ν :=
      ⟨by rw [hν_apply MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
    have hν_noAtom : ∀ B, MeasurableSet B → B ⊆ X_c → 0 < ν B →
        ∃ C ⊆ B, MeasurableSet C ∧ 0 < ν C ∧ ν C < ν B := by
      intro B hBm hBXc hBpos
      by_contra hnot
      push Not at hnot
      have hsplit_at : ∀ C, MeasurableSet C → ν (B ∩ C) = 0 ∨ ν (B \ C) = 0 := by
        intro C hCm
        by_cases h0 : ν (B ∩ C) = 0
        · exact Or.inl h0
        · have hpos : 0 < ν (B ∩ C) := pos_iff_ne_zero.mpr h0
          have hge : ν B ≤ ν (B ∩ C) :=
            hnot (B ∩ C) inter_subset_left (hBm.inter hCm) hpos
          have hadd : ν (B ∩ C) + ν (B \ C) = ν B := measure_inter_add_sdiff B hCm
          have hle : ν (B ∩ C) ≤ ν B := measure_mono inter_subset_left
          have heq : ν (B ∩ C) = ν B := le_antisymm hle hge
          rw [heq] at hadd
          have hdiff0 : ν (B \ C) = 0 := by
            have hadd_r := congrArg ENNReal.toReal hadd
            rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at hadd_r
            have h0r : (ν (B \ C)).toReal = 0 := by linarith
            exact (ENNReal.toReal_eq_zero_iff _).mp h0r |>.resolve_right (measure_ne_top ν _)
          exact Or.inr hdiff0
      let B' : Set X := B ∩ {x | 0 < hfun x}
      have hB'm : MeasurableSet B' := hBm.inter (hh_meas measurableSet_Ioi)
      have hB'sub : B' ⊆ X_c := inter_subset_left.trans hBXc
      have hνB'_eq : ν B' = ν B := by
        have hzero : ν (B \ B') = 0 := by
          rw [hν_apply (hBm.diff hB'm)]
          have hsub0 : ∀ x ∈ (B \ B') ∩ X_c, hfun x = 0 := by
            intro x ⟨⟨hxB, hxnot⟩, _⟩
            have hle : hfun x ≤ 0 := not_lt.mp fun hlt => hxnot ⟨hxB, hlt⟩
            exact le_antisymm hle (hh_nonneg x)
          rw [setIntegral_eq_zero_of_forall_eq_zero hsub0, ENNReal.ofReal_zero]
        have hadd := measure_inter_add_sdiff (μ := ν) B hB'm
        rw [inter_eq_right.mpr inter_subset_left, hzero, add_zero] at hadd
        exact hadd
      have hPB'pos : 0 < P B' := by
        by_contra hle
        have h0 : P B' = 0 := le_antisymm (not_lt.mp hle) zero_le
        have hν0 : ν B' = 0 := by
          rw [hν_apply hB'm, Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left h0),
            integral_zero_measure, ENNReal.ofReal_zero]
        exact hBpos.ne' (hνB'_eq ▸ hν0)
      have hPB'at : IsMeasureAtom P B' := by
        refine ⟨hB'm, hPB'pos, fun C hCm => ?_⟩
        rcases hsplit_at C hCm with h0 | h0
        · left
          have hν0 : ν (B' ∩ C) = 0 :=
            le_antisymm ((measure_mono (inter_subset_inter_left _ inter_subset_left)).trans h0.le) zero_le
          rw [hν_apply (hB'm.inter hCm)] at hν0
          have hint0 : ∫ x in (B' ∩ C) ∩ X_c, hfun x ∂P = 0 := by
            have := (ENNReal.ofReal_eq_zero).mp hν0
            exact le_antisymm this (setIntegral_nonneg ((hB'm.inter hCm).inter hXcm) fun x _ => hh_nonneg x)
          have hEq : (B' ∩ C) ∩ X_c = B' ∩ C := inter_eq_left.mpr (inter_subset_left.trans hB'sub)
          rw [hEq] at hint0
          have hae0 : ∀ᵐ x ∂(P.restrict (B' ∩ C)), hfun x = 0 :=
            (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hh_nonneg) hh_int.integrableOn).mp hint0
          have hae_pos : ∀ᵐ x ∂(P.restrict (B' ∩ C)), 0 < hfun x := by
            rw [ae_restrict_iff' (hB'm.inter hCm)]
            exact Eventually.of_forall fun x hx => hx.1.2
          have hae_false : ∀ᵐ x ∂(P.restrict (B' ∩ C)), False := by
            filter_upwards [hae0, hae_pos] with x hx0 hxp
            linarith
          simpa [Measure.restrict_apply_univ] using ae_iff.mp hae_false
        · right
          have hν0 : ν (B' \ C) = 0 :=
            le_antisymm ((measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans h0.le) zero_le
          rw [hν_apply (hB'm.diff hCm)] at hν0
          have hint0 : ∫ x in (B' \ C) ∩ X_c, hfun x ∂P = 0 := by
            have := (ENNReal.ofReal_eq_zero).mp hν0
            exact le_antisymm this (setIntegral_nonneg ((hB'm.diff hCm).inter hXcm) fun x _ => hh_nonneg x)
          have hEq : (B' \ C) ∩ X_c = B' \ C := inter_eq_left.mpr (sdiff_subset.trans hB'sub)
          rw [hEq] at hint0
          have hae0 : ∀ᵐ x ∂(P.restrict (B' \ C)), hfun x = 0 :=
            (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hh_nonneg) hh_int.integrableOn).mp hint0
          have hae_pos : ∀ᵐ x ∂(P.restrict (B' \ C)), 0 < hfun x := by
            rw [ae_restrict_iff' (hB'm.diff hCm)]
            exact Eventually.of_forall fun x hx => hx.1.2
          have hae_false : ∀ᵐ x ∂(P.restrict (B' \ C)), False := by
            filter_upwards [hae0, hae_pos] with x hx0 hxp
            linarith
          simpa [Measure.restrict_apply_univ] using ae_iff.mp hae_false
      exact hnoAt B' hB'm hB'sub hPB'at
    let α : ℝ := ∫ x in X_c, inner ℝ (fMin x) (v' x) ∂P
    let β : ℝ := ∫ x in X_c, inner ℝ (fMax x) (v' x) ∂P
    have hαβ : α ≤ β := by
      refine setIntegral_mono_on (hint_of_sel (fun x => hgMin_A (v' x)) hfMin_m.aestronglyMeasurable).integrableOn
        (hint_of_sel (fun x => hgMax_A (v' x)) hfMax_m.aestronglyMeasurable).integrableOn hXcm
        fun x _ => hgMax_ge (v' x) (fMin x) (hgMin_A (v' x))
    have hνXc : ν X_c = ENNReal.ofReal (β - α) := by
      rw [hν_apply hXcm, inter_self]
      congr 1
      exact integral_sub (hint_of_sel (fun x => hgMax_A (v' x)) hfMax_m.aestronglyMeasurable).integrableOn
        (hint_of_sel (fun x => hgMin_A (v' x)) hfMin_m.aestronglyMeasurable).integrableOn
    let S := {r : ℝ | ∃ f : X → Euc d, (∀ x, f x ∈ A) ∧ AEStronglyMeasurable f P ∧
      r = ∫ x, inner ℝ (f x) (v x) ∂P}
    have hSeq : S = range atomicVal + Set.Icc α β := by
      ext r
      constructor
      · rintro ⟨f, hfA, hfae, rfl⟩
        rw [hint_eq_v hfA hfae]
        have hf_int := hint_of_sel hfA hfae
        rw [← integral_add_compl hXam hf_int]
        have ha_ex : ∀ n : ℕ, ∃ an : ↥A, ∀ᵐ x ∂(P.restrict (E n)), f x = an.1 := by
          intro n
          rcases hEat n with h0 | hat
          · refine ⟨⟨a₀, ha₀A⟩, ?_⟩
            simp [h0]
          · obtain ⟨c, hc⟩ := aestronglyMeasurable_euc_const_ae_on_atom P hat hfae
            exact ⟨⟨c, aestronglyMeasurable_const_mem_of_range P hat hfA hc⟩, hc⟩
        choose a ha using ha_ex
        have hXa_eq : (∫ x in X_a, inner ℝ (f x) (v' x) ∂P) = atomicVal a := by
          rw [integral_iUnion hEm hEdisj hf_int.integrableOn]
          refine tsum_congr fun n => ?_
          calc
            (∫ x in E n, inner ℝ (f x) (v' x) ∂P)
                = ∫ _ in E n, inner ℝ (a n).1 (v_atom n) ∂P := by
                  refine integral_congr_ae ?_
                  filter_upwards [ha n, hv_eq_atom n] with x hfx hvx
                  rw [hfx, hvx]
            _ = (P (E n)).toReal * inner ℝ (a n).1 (v_atom n) := by
              rw [setIntegral_const, smul_eq_mul, measureReal_def]
        have hXc_mem : (∫ x in X_c, inner ℝ (f x) (v' x) ∂P) ∈ Set.Icc α β := by
          constructor
          · refine setIntegral_mono_on
              (hint_of_sel (fun x => hgMin_A (v' x)) hfMin_m.aestronglyMeasurable).integrableOn
              hf_int.integrableOn hXcm fun x _ => hgMin_le (v' x) (f x) (hfA x)
          · refine setIntegral_mono_on hf_int.integrableOn
              (hint_of_sel (fun x => hgMax_A (v' x)) hfMax_m.aestronglyMeasurable).integrableOn
              hXcm fun x _ => hgMax_ge (v' x) (f x) (hfA x)
        exact ⟨atomicVal a, mem_range_self a, _, hXc_mem, hXa_eq ▸ rfl⟩
      · rintro ⟨ra, ⟨a, rfl⟩, y, ⟨hyα, hyβ⟩, rfl⟩
        have htarget : ENNReal.ofReal (y - α) ≤ ν X_c := by
          rw [hνXc]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        obtain ⟨Fc, hFcXc, hFcm, hFc_eq⟩ := sierpinski_exists_measure_eq ν hXcm hν_noAtom htarget
        let fAtom : X → Euc d := fun x =>
          if h : ∃ n, x ∈ E n then (a (@Nat.find _ (Classical.decPred _) h)).1 else a₀
        have hfAtom_eq : ∀ n, ∀ x ∈ E n, fAtom x = (a n).1 := by
          intro n x hx
          have hex : ∃ m, x ∈ E m := ⟨n, hx⟩
          have hfind : @Nat.find _ (Classical.decPred _) hex = n := by
            set kfind := @Nat.find _ (Classical.decPred _) hex
            rcases lt_trichotomy kfind n with hlt | heq | hgt
            · have hkmem : x ∈ E kfind := @Nat.find_spec _ (Classical.decPred _) hex
              exact False.elim ((disjoint_left.mp (hEdisj (Nat.ne_of_lt hlt))) hkmem hx)
            · exact heq
            · exact False.elim (@Nat.find_min _ (Classical.decPred _) hex n hgt hx)
          simp only [fAtom, dif_pos hex, hfind]
        have hfAtom_meas : Measurable fAtom := by
          intro U _
          have heq : fAtom ⁻¹' U =
              (⋃ n : {n : ℕ // (a n).1 ∈ U}, E n.1) ∪ (if a₀ ∈ U then X_c else ∅) := by
            ext x
            simp only [mem_preimage, mem_union, mem_iUnion, Subtype.exists]
            by_cases hxXa : x ∈ X_a
            · obtain ⟨n, hxn⟩ := mem_iUnion.mp hxXa
              rw [hfAtom_eq n x hxn]
              have hxnot : x ∉ X_c := fun h => h hxXa
              constructor
              · intro hU
                left
                exact ⟨n, hU, hxn⟩
              · rintro (⟨m, hmU, hxm⟩ | hif)
                · have hmn : m = n := by
                    by_contra hne
                    exact (disjoint_left.mp (hEdisj hne)) hxm hxn
                  exact hmn ▸ hmU
                · split_ifs at hif with _
                  · exact absurd hif hxnot
                  · exact False.elim hif
            · have hx_not_ex : ¬ ∃ n, x ∈ E n := fun hex => hxXa (mem_iUnion.mpr hex)
              have hf0 : fAtom x = a₀ := by simp [fAtom, dif_neg hx_not_ex]
              rw [hf0]
              constructor
              · intro ha0U
                right
                rw [if_pos ha0U]
                exact hxXa
              · rintro (⟨n, _, hxn⟩ | hif)
                · exact absurd (mem_iUnion.mpr ⟨n, hxn⟩) hxXa
                · split_ifs at hif with ha0U
                  · exact ha0U
                  · exact False.elim hif
          rw [heq]
          refine (MeasurableSet.iUnion fun (n : {n : ℕ // (a n).1 ∈ U}) => hEm n.1).union ?_
          split_ifs <;> [exact hXcm; exact MeasurableSet.empty]
        let fC : X → Euc d := fun x => if x ∈ Fc then fMax x else fMin x
        have hfC_meas : Measurable fC := Measurable.ite hFcm hfMax_m hfMin_m
        let f : X → Euc d := fun x => if x ∈ X_a then fAtom x else fC x
        have hf_meas : Measurable f := Measurable.ite hXam hfAtom_meas hfC_meas
        have hfA : ∀ x, f x ∈ A := by
          intro x
          by_cases hxXa : x ∈ X_a
          · simp only [f, if_pos hxXa]
            by_cases hex : ∃ n, x ∈ E n
            · simp only [fAtom, dif_pos hex]
              exact (a _).2
            · simp only [fAtom, dif_neg hex]
              exact ha₀A
          · simp only [f, if_neg hxXa, fC]
            split_ifs
            · exact hgMax_A (v' x)
            · exact hgMin_A (v' x)
        refine ⟨f, hfA, hf_meas.aestronglyMeasurable, ?_⟩
        rw [hint_eq_v hfA hf_meas.aestronglyMeasurable]
        have hf_int := hint_of_sel hfA hf_meas.aestronglyMeasurable
        rw [← integral_add_compl hXam hf_int]
        have h1 : (∫ x in X_a, inner ℝ (f x) (v' x) ∂P) = atomicVal a := by
          rw [integral_iUnion hEm hEdisj hf_int.integrableOn]
          refine tsum_congr fun n => ?_
          calc
            (∫ x in E n, inner ℝ (f x) (v' x) ∂P)
                = ∫ _ in E n, inner ℝ (a n).1 (v_atom n) ∂P := by
                  refine integral_congr_ae ?_
                  filter_upwards [hv_eq_atom n, ae_restrict_mem (hEm n)] with x hvx hxn
                  have hxa : x ∈ X_a := mem_iUnion.mpr ⟨n, hxn⟩
                  simp only [f, if_pos hxa, hfAtom_eq n x hxn, hvx]
            _ = (P (E n)).toReal * inner ℝ (a n).1 (v_atom n) := by
              rw [setIntegral_const, smul_eq_mul, measureReal_def]
        have h2 : (∫ x in X_c, inner ℝ (f x) (v' x) ∂P) = y := by
          have hint_eq_c : ∫ x in X_c, inner ℝ (f x) (v' x) ∂P =
              ∫ x in X_c, (inner ℝ (fMin x) (v' x) + Fc.indicator hfun x) ∂P := by
            refine setIntegral_congr_fun hXcm fun x hxXc => ?_
            have hxnot : x ∉ X_a := hxXc
            simp only [f, if_neg hxnot, fC]
            by_cases hxFc : x ∈ Fc
            · simp [hxFc, hfun, indicator_of_mem]
            · simp [hxFc, indicator_of_notMem]
          rw [hint_eq_c, integral_add
            (hint_of_sel (fun x => hgMin_A (v' x)) hfMin_m.aestronglyMeasurable).integrableOn
            (hh_int.indicator hFcm).integrableOn]
          have hFc_int : ∫ x in X_c, Fc.indicator hfun x ∂P = ∫ x in Fc, hfun x ∂P := by
            rw [setIntegral_indicator hFcm, inter_comm, inter_eq_left.mpr hFcXc]
          have hFc_val : ∫ x in Fc, hfun x ∂P = y - α := by
            rw [hν_apply hFcm, inter_eq_left.mpr hFcXc] at hFc_eq
            have hnonneg : 0 ≤ ∫ x in Fc, hfun x ∂P := setIntegral_nonneg hFcm fun x _ => hh_nonneg x
            have hreal := congrArg ENNReal.toReal hFc_eq
            rwa [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofReal (sub_nonneg.mpr hyα)] at hreal
          rw [hFc_int, hFc_val]
          change α + (y - α) = y
          ring
        rw [h1, h2]
    change IsCompact S
    rw [hSeq]
    exact hSa_compact.add isCompact_Icc
  · rw [not_nonempty_iff_eq_empty] at hAne
    subst hAne
    have hset : {r : ℝ | ∃ f : X → Euc d, (∀ x, f x ∈ (∅ : Set (Euc d))) ∧
        AEStronglyMeasurable f P ∧ r = ∫ x, inner ℝ (f x) (v x) ∂P} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro f hf _
      have hX : (Set.univ : Set X).Nonempty := nonempty_of_measure_ne_zero (μ := P) (by simp)
      exact False.elim (hf hX.some)
    rw [hset]
    exact isCompact_empty
