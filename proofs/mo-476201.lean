import OMAStatements.S_mo_476201
import Mathlib

open OMA.S_mo_476201
open Topology

theorem OMA.aux_exists_pt.{u} (w : ℕ → ℝ) (s : Finset ℕ) (h0 : ∀ i, 0 ≤ w i)
    (hs : ∀ i, i ∉ s → w i = 0) (hsum : ∑ i ∈ s, w i = 1) :
    ∃ p : JoinPoint PUnit.{u+1}, p.val.1 = w ∧ ∀ i, (p.val.2 i = none ↔ w i = 0) := by
  refine ⟨chartMap s (⟨fun i => w i, fun i => h0 i, ?_⟩, fun _ => PUnit.unit), ?_, ?_⟩
  · rw [Finset.sum_coe_sort s w]; exact hsum
  · funext i
    by_cases hi : i ∈ s
    · simp [chartMap, chartPoint, hi]
    · simp [chartMap, chartPoint, hi, hs i hi]
  · intro i
    by_cases hi : i ∈ s
    · simp [chartMap, chartPoint, hi]
    · simp [chartMap, chartPoint, hi, hs i hi]

theorem OMA.aux_chartMap_inj.{u} (s : Finset ℕ) :
    Function.Injective (chartMap (G := PUnit.{u+1}) s) := by
  intro p q h
  have h1 : (chartPoint s p).1 = (chartPoint s q).1 :=
    congrArg (fun z : JoinPoint PUnit.{u+1} => z.val.1) h
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subsingleton.elim _ _)
  have h2 := congrFun h1 i.1
  simpa [chartPoint, i.2] using h2

theorem OMA.aux_key.{u} :
    realizationTopology PUnit.{u+1} ≠ strongTopology PUnit.{u+1} := by
  intro h1
  -- the sequence of points
  have hx : ∀ n : ℕ, ∃ p : JoinPoint PUnit.{u+1},
      p.val.1 = (fun k : ℕ => if k = 0 then 1 - 1 / ((n : ℝ) + 2)
        else if k = n + 2 then 1 / ((n : ℝ) + 2) else 0) ∧
      ∀ i, (p.val.2 i = none ↔ (fun k : ℕ => if k = 0 then 1 - 1 / ((n : ℝ) + 2)
        else if k = n + 2 then 1 / ((n : ℝ) + 2) else 0) i = 0) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hn]; linarith
    refine OMA.aux_exists_pt _ {0, n + 2} ?_ ?_ ?_
    · intro i
      split_ifs
      · linarith
      · positivity
      · exact le_rfl
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hi.1, hi.2]
    · rw [Finset.sum_pair (by omega)]
      simp
  choose x hx1 hx2 using hx
  -- the limit point
  obtain ⟨e, he1, he2⟩ := OMA.aux_exists_pt.{u} (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) {0}
    (fun i => by split_ifs <;> norm_num)
    (fun i hi => by
      simp only [Finset.mem_singleton] at hi
      simp [hi])
    (by simp)
  -- facts about the points
  have hx0 : ∀ n, (x n).val.1 0 = 1 - 1 / ((n : ℝ) + 2) := by
    intro n; rw [hx1]; simp
  have hxk : ∀ n k, k ≠ 0 → k ≠ n + 2 → (x n).val.1 k = 0 := by
    intro n k hk hk2; rw [hx1]; simp [hk, hk2]
  have hxn : ∀ n, (x n).val.1 (n + 2) ≠ 0 := by
    intro n; rw [hx1]
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp
    positivity
  have hxl : ∀ n, (x n).val.2 0 ≠ none := by
    intro n hc
    have h4 : (1 : ℝ) - 1 / ((n : ℝ) + 2) = 0 := by simpa using (hx2 n 0).1 hc
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith
  have he0 : e.val.1 0 = 1 := by rw [he1]; simp
  have hek : ∀ k, k ≠ 0 → e.val.1 k = 0 := by
    intro k hk; rw [he1]; simp [hk]
  have hel : ∀ i, i ≠ 0 → e.val.2 i = none := by
    intro i hi
    exact (he2 i).2 (by simp [hi])
  -- closedness in the realization topology
  have hA : IsClosed[realizationTopology PUnit.{u+1}] (Set.range x) := by
    unfold realizationTopology
    rw [isClosed_iSup_iff]
    intro s
    rw [isClosed_coinduced]
    apply Set.Finite.isClosed
    have hB : (x '' {n | n + 2 ∈ s}).Finite := by
      apply Set.Finite.image
      exact s.finite_toSet.preimage (add_left_injective 2).injOn
    refine (hB.preimage (OMA.aux_chartMap_inj s).injOn).subset ?_
    rintro p ⟨n, hn⟩
    refine ⟨n, ?_, hn⟩
    by_contra hns
    have hns' : n + 2 ∉ s := hns
    have hz : (chartMap s p).val.1 (n + 2) = 0 := by
      simp [chartMap, chartPoint, hns']
    rw [← hn] at hz
    exact hxn n hz
  -- convergence in the strong topology
  have hT : Filter.Tendsto x Filter.atTop (@nhds _ (strongTopology PUnit.{u+1}) e) := by
    unfold strongTopology
    rw [nhds_inf, Filter.tendsto_inf]
    constructor
    · rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
      intro k
      by_cases hk : k = 0
      · subst hk
        have : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
        rw [he0]
        simpa [Function.comp_def, hx0] using this
      · rw [hek k hk]
        apply tendsto_atTop_of_eventually_const (i₀ := k)
        intro n hn
        exact hxk n k hk (by omega)
    · rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]
      rintro U ⟨i, V, hV, rfl⟩ heU
      obtain ⟨u, hu, hue⟩ := heU
      have hi : i = 0 := by
        by_contra hi
        rw [hel i hi] at hue
        exact Option.some_ne_none _ hue
      subst hi
      apply Filter.Eventually.of_forall
      intro n
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hxl n)
      exact ⟨u, hu, by rw [hv, Subsingleton.elim u v]⟩
  rw [h1] at hA
  have hmem : e ∈ Set.range x := by
    let _ := strongTopology PUnit.{u+1}
    exact hA.mem_of_tendsto hT (Filter.Eventually.of_forall fun n => Set.mem_range_self n)
  obtain ⟨n, hn⟩ := hmem
  have h3 := hx0 n
  rw [hn, he0] at h3
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have : 1 / ((n : ℝ) + 2) > 0 := by positivity
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476201.main) := by
  intro h
  exact OMA.aux_key (h PUnit)
