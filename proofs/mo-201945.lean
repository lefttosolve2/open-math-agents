import OMAStatements.S_mo_201945
import Mathlib

namespace OMA.MO201945

open Filter Topology Set Classical

/-- The space: `Option ℝ`; every `some d` is isolated, and the neighbourhoods of `none` are the
sets containing `none` and all but countably many `some d`. -/
abbrev Pt : Type := Option ℝ

noncomputable instance instTopPt : TopologicalSpace Pt :=
  nhdsAdjoint (none : Option ℝ) (Filter.map some (Filter.cocountable : Filter ℝ))

lemma isOpen_iff (s : Set Pt) :
    IsOpen s ↔ ((none : Pt) ∈ s → {d : ℝ | (some d : Pt) ∉ s}.Countable) := by
  show ((none : Option ℝ) ∈ s → s ∈ Filter.map some (Filter.cocountable : Filter ℝ)) ↔ _
  rw [Filter.mem_map, mem_cocountable]
  rfl

lemma isOpen_of_notMem {s : Set Pt} (h : (none : Pt) ∉ s) : IsOpen s :=
  (isOpen_iff s).2 (fun h' => absurd h' h)

lemma isOpen_singleton_some (d : ℝ) : IsOpen ({(some d : Pt)} : Set Pt) :=
  isOpen_of_notMem (by simp)

instance instT1Pt : T1Space Pt := ⟨fun x => by
  rw [← isOpen_compl_iff, isOpen_iff]
  intro _
  refine Set.Subsingleton.countable ?_
  intro a ha b hb
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at ha hb
  exact Option.some_injective _ (ha.trans hb.symm)⟩

lemma continuous_ind {S : Set Pt} (ho : IsOpen S) (hc : IsClosed S) :
    Continuous (fun y : Pt => if y ∈ S then (1 : unitInterval) else 0) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ S
  · refine (continuousAt_const (y := (1 : unitInterval))).congr ?_
    filter_upwards [ho.mem_nhds hy] with z hz
    simp [hz]
  · refine (continuousAt_const (y := (0 : unitInterval))).congr ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hy] with z hz
    simp [show z ∉ S from hz]

instance instCRPt : CompletelyRegularSpace Pt := ⟨fun x K hK hx => by
  rcases x with _ | d
  · refine ⟨_, continuous_ind (isOpen_of_notMem hx) hK,
      by simp [hx], fun y hy => by simp [hy]⟩
  · refine ⟨_,
      continuous_ind (S := ({(some d : Pt)}ᶜ : Set Pt)) isClosed_singleton.isOpen_compl
        (isOpen_singleton_some d).isClosed_compl,
      by simp, fun y hy => ?_⟩
    have : y ≠ (some d : Pt) := fun h => hx (h ▸ hy)
    simp [this]⟩

instance instT35Pt : T35Space Pt := {}

lemma compact_finite {K : Set Pt} (hK : IsCompact K) : K.Finite := by
  by_contra hinf
  have hinf' : (K \ {(none : Pt)}).Infinite := Set.Infinite.sdiff hinf (Set.finite_singleton _)
  have := hinf'.to_subtype
  let φ := Infinite.natEmbedding ↥(K \ {(none : Pt)})
  set B : Set Pt := Set.range (fun n => (φ n : Pt)) with hB
  have hBK : B ⊆ K := by rintro _ ⟨n, rfl⟩; exact (φ n).2.1
  have hBnone : (none : Pt) ∉ B := by rintro ⟨n, hn⟩; exact (φ n).2.2 hn
  have hBc : B.Countable := Set.countable_range _
  have hBinf : B.Infinite :=
    Set.infinite_range_of_injective (fun a b h => φ.injective (Subtype.ext h))
  have hBclosed : IsClosed B := by
    rw [← isOpen_compl_iff, isOpen_iff]
    intro _
    have : {d : ℝ | (some d : Pt) ∉ Bᶜ} = (some : ℝ → Pt) ⁻¹' B := by ext d; simp
    rw [this]
    exact hBc.preimage_of_injOn (Option.some_injective ℝ).injOn
  have hBcomp : IsCompact B := hK.of_isClosed_subset hBclosed hBK
  have hBdisc : IsDiscrete B := by
    refine IsDiscrete.of_nhdsWithin fun x hx => ?_
    have hxn : (none : Pt) ∉ ({x} : Set Pt) := by
      intro h
      exact hBnone (by rw [Set.mem_singleton_iff.1 h]; exact hx)
    exact nhdsWithin_le_nhds.trans
      (le_of_eq ((isOpen_singleton_iff_nhds_eq_pure x).1 (isOpen_of_notMem hxn)))
  exact hBinf (hBcomp.finite hBdisc)

lemma inducing_coe : Topology.IsInducing (fun f : C(Pt, ℝ) => (f : Pt → ℝ)) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · exact continuous_iff_le_induced.1 continuous_coeFun
  · rw [ContinuousMap.compactOpen_eq]
    refine le_generateFrom ?_
    rintro _ ⟨K, hK, U, hU, rfl⟩
    have hU' : IsOpen U := hU
    have hK' : IsCompact K := hK
    rw [isOpen_induced_iff]
    refine ⟨{g : Pt → ℝ | ∀ x ∈ K, g x ∈ U}, ?_, rfl⟩
    have : {g : Pt → ℝ | ∀ x ∈ K, g x ∈ U} = ⋂ x ∈ K, (fun g : Pt → ℝ => g x) ⁻¹' U := by
      ext g; simp
    rw [this]
    exact (compact_finite hK').isOpen_biInter (fun x _ => hU'.preimage (continuous_apply x))

/-- Functions vanishing at `none` whose values on the isolated points have absolute sum `≤ 1`. -/
def KS : Set (Pt → ℝ) := {g | g none = 0 ∧ ∀ s : Finset ℝ, ∑ d ∈ s, |g (some d)| ≤ 1}

lemma KS_abs_le {g : Pt → ℝ} (hg : g ∈ KS) (x : Pt) : |g x| ≤ 1 := by
  rcases x with _ | d
  · rw [hg.1]; simp
  · simpa using hg.2 {d}

lemma KS_compact : IsCompact KS := by
  have h1 : IsCompact (Set.pi Set.univ (fun _ : Pt => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine h1.of_isClosed_subset ?_ ?_
  · have : KS = {g : Pt → ℝ | g none = 0} ∩
        ⋂ s : Finset ℝ, {g : Pt → ℝ | ∑ d ∈ s, |g (some d)| ≤ 1} := by
      ext g; simp [KS]
    rw [this]
    exact (isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_iInter fun s => isClosed_le
        (continuous_finsetSum _ fun d _ => (continuous_apply _).abs) continuous_const)
  · intro g hg x _
    exact abs_le.1 (KS_abs_le hg x)

lemma KS_continuous {g : Pt → ℝ} (hg : g ∈ KS) : Continuous g := by
  have hsum : Summable (fun d : ℝ => |g (some d)|) :=
    summable_of_sum_le (fun d => abs_nonneg _) hg.2
  have hcount : {d : ℝ | g (some d) ≠ 0}.Countable := by
    refine hsum.countable_support.mono ?_
    intro d hd
    simpa [Function.mem_support] using hd
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff]
  intro h0
  refine hcount.mono ?_
  intro d hd h
  apply hd
  show g (some d) ∈ s
  rw [h, ← hg.1]
  exact h0

/-- The counterexample set. -/
def E : Set C(Pt, ℝ) := {f | (f : Pt → ℝ) ∈ KS}

lemma E_compact : IsCompact E := by
  rw [inducing_coe.isCompact_iff]
  have : (fun f : C(Pt, ℝ) => (f : Pt → ℝ)) '' E = KS := by
    ext g; constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro hg; exact ⟨⟨g, KS_continuous hg⟩, hg, rfl⟩
  rw [this]; exact KS_compact

lemma E_conv : ∀ a b : ℝ, |a| + |b| ≤ 1 → ∀ f ∈ E, ∀ g ∈ E, a • f + b • g ∈ E := by
  intro a b hab f hf g hg
  refine ⟨?_, fun s => ?_⟩
  · show a * f none + b * g none = 0
    rw [hf.1, hg.1]; ring
  · calc ∑ d ∈ s, |(a • f + b • g : C(Pt, ℝ)) (some d)|
        ≤ ∑ d ∈ s, (|a| * |f (some d)| + |b| * |g (some d)|) := by
          refine Finset.sum_le_sum fun d _ => ?_
          show |a * f (some d) + b * g (some d)| ≤ _
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ = |a| * ∑ d ∈ s, |f (some d)| + |b| * ∑ d ∈ s, |g (some d)| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ |a| * 1 + |b| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.2 s) (abs_nonneg a))
            (mul_le_mul_of_nonneg_left (hg.2 s) (abs_nonneg b))
      _ ≤ 1 := by linarith

lemma sup_none : sSup ((fun f : C(Pt, ℝ) => f none) '' E) = 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨0, ?_, rfl⟩, ?_⟩
  · exact ⟨rfl, fun s => by simp⟩
  · rintro _ ⟨f, hf, rfl⟩; exact le_of_eq hf.1

lemma sup_some (d : ℝ) : sSup ((fun f : C(Pt, ℝ) => f (some d)) '' E) = 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · have hg : (fun x : Pt => if x = (some d : Pt) then (1 : ℝ) else 0) ∈ KS := by
      refine ⟨by simp, fun s => ?_⟩
      have h1 : ∀ d' : ℝ, |(if (some d' : Pt) = (some d : Pt) then (1 : ℝ) else 0)|
          = if d' = d then 1 else 0 := by
        intro d'; by_cases h : d' = d <;> simp [h]
      simp only [h1, Finset.sum_ite_eq']
      split_ifs <;> norm_num
    exact ⟨⟨_, KS_continuous hg⟩, hg, by simp⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (le_abs_self _).trans (KS_abs_le hf (some d))

end OMA.MO201945

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201945.main) := by
  intro h
  have hcl : IsCompact (closure OMA.MO201945.E) := by
    rw [OMA.MO201945.E_compact.isClosed.closure_eq]; exact OMA.MO201945.E_compact
  have hc := h OMA.MO201945.Pt OMA.MO201945.E OMA.MO201945.E_conv hcl
  have hopen := (OMA.MO201945.isOpen_iff _).1 ((isOpen_Iio (a := (1 / 2 : ℝ))).preimage hc)
    (by
      show sSup ((fun f : C(OMA.MO201945.Pt, ℝ) => f none) '' OMA.MO201945.E) < 1 / 2
      rw [OMA.MO201945.sup_none]; norm_num)
  refine Set.not_countable_univ (α := ℝ) (hopen.mono ?_)
  intro d _ hd
  have hd' : sSup ((fun f : C(OMA.MO201945.Pt, ℝ) => f (some d)) '' OMA.MO201945.E) < 1 / 2 := hd
  rw [OMA.MO201945.sup_some] at hd'
  norm_num at hd'
