import OMAStatements.S_mo_356934
import Mathlib
open OMA.S_mo_356934 Set Filter Topology
private lemma kc (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] : K X := fun _ h => h X (ContinuousMap.id X)
private lemma wh (X : Type) [TopologicalSpace X] [T2Space X] : WH X := fun _ _ _ _ f => (isCompact_range f.continuous).isClosed
private lemma point {Y : Type} [TopologicalSpace Y] (w : WH Y) (y : Y) : IsClosed ({y} : Set Y) := by
  rw [← Set.range_const (ι := PUnit)]; exact w PUnit (ContinuousMap.const PUnit y)
private abbrev I := unitInterval
private noncomputable def g : C(I,I) := ⟨fun x => ⟨x.val / 2, by constructor <;> linarith [x.property.1,x.property.2]⟩, by fun_prop⟩
private def q : C(I,PUnit) := ContinuousMap.const _ PUnit.unit
private lemma invc {Y : Type} [TopologicalSpace Y] (w : WH Y) (h : C(I,Y)) (e : h.comp (ContinuousMap.id I) = h.comp g) (x : I) : h x = h 0 := by
  let s (n : ℕ) : I := ⟨(1/2 : ℝ)^n * x.val, ⟨mul_nonneg (by positivity) x.property.1, by have a := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1) (n := n); nlinarith [x.property.2,mul_nonneg (sub_nonneg.mpr a) x.property.1]⟩⟩
  have hs : ∀ n, h (s n) = h x := by
    intro n; induction n with
    | zero => simp [s]
    | succ n ih =>
      have E := DFunLike.congr_fun e (s n)
      have H : s (n+1) = g (s n) := by ext; simp [s,g,pow_succ]; ring
      rw [H]; exact E.symm.trans ih
  have lim : Tendsto s atTop (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    simpa [s] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).mul_const x.val
  exact ((point w (h x)).mem_of_tendsto (h.continuous.continuousAt.tendsto.comp lim) (Eventually.of_forall hs)).symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356934.main) := by
  classical
  intro H
  have F := H I I PUnit (kc _) (wh _) (kc _) (wh _) (kc _) (wh _) (ContinuousMap.id I) g q Topology.IsClosedEmbedding.id (g.continuous.isClosedEmbedding (by intro x y h; apply Subtype.ext; have hx := congrArg Subtype.val h; simpa [g] using hx)) rfl (by
    intro Y _ _ w h e
    refine ⟨ContinuousMap.const _ (h 0), ?_, ?_⟩
    · ext x; exact (invc w h e x).symm
    · intro u hu; ext z; exact DFunLike.congr_fun hu 0)
  let t := TopologicalSpace.coinduced (fun x : I => decide (x = 0)) inferInstance
  letI : TopologicalSpace Bool := t
  let p : C(I,Bool) := ⟨fun x => decide (x = 0), continuous_coinduced_rng⟩
  have k : K Bool := fun U h => h I p
  obtain ⟨u,hu,_⟩ := F Bool k p (by
    ext x
    change decide (x = 0) = decide (g x = 0)
    have E : g x = 0 ↔ x = 0 := by
      constructor
      · intro hx; apply Subtype.ext; have hv := congrArg Subtype.val hx; simpa [g] using hv
      · rintro rfl; apply Subtype.ext; norm_num [g]
    simpa only [E])
  have a := DFunLike.congr_fun hu (0:I)
  have b := DFunLike.congr_fun hu (1:I)
  change u PUnit.unit = decide ((0:I) = 0) at a
  change u PUnit.unit = decide ((1:I) = 0) at b
  simp at a b
  simp_all
