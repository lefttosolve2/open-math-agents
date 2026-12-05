import OMAStatements.S_mo_476201
import Mathlib

open OMA.S_mo_476201 Filter Topology

universe u

noncomputable def OMA.wpt (s : Finset ℕ) (w : ↥s → ℝ) (h0 : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) :
    JoinPoint PUnit.{u+1} := chartMap s (⟨w, h0, h1⟩, fun _ => PUnit.unit)

theorem OMA.qlem (n : ℕ) : ∃ q : JoinPoint PUnit.{u+1},
    (∀ i, q.val.1 i = if i = 0 then 1 - (1/2:ℝ)^(n+1) else if i = n+2 then (1/2:ℝ)^(n+1) else 0)
    ∧ q.val.2 0 = some PUnit.unit := by
  have hp : (0:ℝ) < (1/2)^(n+1) := by positivity
  have hq : (1/2:ℝ)^(n+1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let s : Finset ℕ := {0, n+2}
  let w : ↥s → ℝ := fun x => if x.1 = 0 then 1 - (1/2:ℝ)^(n+1) else (1/2:ℝ)^(n+1)
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    simp only [w]; split_ifs <;> linarith
  have hw1 : ∑ x, w x = 1 := by
    rw [Finset.sum_coe_sort s (fun x => if x = 0 then 1 - (1/2:ℝ)^(n+1) else (1/2:ℝ)^(n+1))]
    simp [s, Finset.sum_pair]
  refine ⟨OMA.wpt s w hw0 hw1, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · simp [OMA.wpt, chartMap, chartPoint, hi, s, w]
    · by_cases hij : i = n+2
      · simp [OMA.wpt, chartMap, chartPoint, hij, s, w]
      · simp [OMA.wpt, chartMap, chartPoint, hi, hij, s, w]
  · have : (1 - (1/2:ℝ)^(n+1)) ≠ 0 := by linarith
    simp [OMA.wpt, chartMap, chartPoint, s, w]
    intro h
    have e : ((2:ℝ)^(n+1))⁻¹ = (1/2)^(n+1) := by rw [one_div, inv_pow]
    apply this; rw [← e]; exact h

theorem OMA.aux (h : type_of% @OMA.S_mo_476201.main.{u}) : False := by
  have key := h PUnit.{u+1}
  let U : Set (JoinPoint PUnit.{u+1}) := {p | ∀ i, p.val.1 i < (2:ℝ) / 2 ^ i}
  have hU : @IsOpen _ (realizationTopology PUnit.{u+1}) U := by
    unfold realizationTopology
    rw [isOpen_iSup_iff]
    intro s
    rw [isOpen_coinduced]
    have e : chartMap (G := PUnit.{u+1}) s ⁻¹' U = {p : JoinChart PUnit.{u+1} s | ∀ j : s, p.1.val j < (2:ℝ) / 2 ^ (j:ℕ)} := by
      ext p
      constructor
      · intro hp j
        have := hp j
        simpa [chartMap, chartPoint] using this
      · intro hp i
        by_cases hi : i ∈ s
        · simpa [chartMap, chartPoint, hi] using hp ⟨i, hi⟩
        · simp [chartMap, chartPoint, hi] <;> positivity
    rw [e, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)) continuous_const
  rw [key] at hU
  let w0 : ↥({0} : Finset ℕ) → ℝ := fun _ => 1
  let d0 : JoinPoint PUnit.{u+1} := OMA.wpt {0} w0 (fun _ => zero_le_one) (by simp [w0])
  have d0v : ∀ i, d0.val.1 i = if i = 0 then 1 else 0 := by
    intro i
    by_cases hi : i = 0 <;> simp [d0, OMA.wpt, chartMap, chartPoint, hi, w0]
  have d0l : ∀ i, i ≠ 0 → d0.val.2 i = none := by
    intro i hi
    simp [d0, OMA.wpt, chartMap, chartPoint, hi]
  have d0U : d0 ∈ U := by
    intro i
    rw [d0v]
    split_ifs with hi
    · subst hi; norm_num
    · positivity
  choose q hq1 hq2 using fun n => OMA.qlem.{u} n
  have ht : Tendsto q atTop
      (@nhds _ (TopologicalSpace.induced (fun p : JoinPoint PUnit.{u+1} => p.val.1) inferInstance ⊓
        TopologicalSpace.generateFrom
          {U | ∃ (i : ℕ) (V : Set PUnit.{u+1}), IsOpen V ∧ U = {p | p.val.2 i ∈ Option.some '' V}}) d0) := by
    rw [nhds_inf, tendsto_inf]
    constructor
    · rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
      intro a
      show Tendsto (fun n => (q n).val.1 a) atTop (𝓝 (d0.val.1 a))
      have hg : Tendsto (fun n : ℕ => (1/2:ℝ)^(n+1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
      by_cases ha : a = 0
      · subst ha
        simp only [hq1, d0v, if_true]
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hg
      · rw [d0v]
        simp only [ha, if_false]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop a] with n hn
        rw [hq1]; simp [ha]; omega
    · rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]
      rintro s ⟨i, V, hV, rfl⟩ hd
      simp only [Set.mem_setOf_eq] at hd
      by_cases hi : i = 0
      · subst hi
        obtain ⟨x, hx, hx2⟩ := hd
        have : x = PUnit.unit := Subsingleton.elim _ _
        subst this
        exact Eventually.of_forall fun n => by
          show (q n).val.2 0 ∈ Option.some '' V
          rw [hq2]; exact ⟨_, hx, rfl⟩
      · rw [d0l i hi] at hd
        obtain ⟨x, _, hx⟩ := hd
        cases hx
  have hev : ∀ᶠ n in atTop, q n ∈ U := ht (@IsOpen.mem_nhds _ (strongTopology PUnit.{u+1}) d0 U hU d0U)
  obtain ⟨n, hn⟩ := hev.exists
  have := hn (n+2)
  rw [hq1, if_neg (by omega), if_pos rfl] at this
  have h2 : (2:ℝ) / 2 ^ (n+2) = (1/2)^(n+1) := by
    rw [div_pow, one_pow, pow_add]; field_simp; ring
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476201.main) := fun h => OMA.aux h
