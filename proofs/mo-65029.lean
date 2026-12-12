import OMAStatements.S_mo_65029
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exceptional sets in Egorov's theorem

Source https://mathoverflow.net/questions/65029 by Acky.
Proof by @kimihiro64. For exact realization take the least feasible
cutoff separately at each level. Decreasing a cutoff enlarges its tail,
so these simultaneous choices preserve every possible witness.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace OMA.S_mo_65029

section
variable {I D A : Set ℝ} {u : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

lemma tol_pos (k : ℕ) : 0 < tol k := by
  unfold tol
  positivity

lemma tol_zero : Tendsto (fun n => ENNReal.ofReal (tol n)) atTop (𝓝 0) := by
  simpa only [tol, ENNReal.ofReal_zero] using
    (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

/-- Use the forced limit off D. Inside D choose a value different from
any possible limit, so that even literal threshold unions contain D. -/
def chosen (u : ℕ → ℝ → ℝ) (D : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ D then limUnder atTop (fun n => u n x) + 1
    else limUnder atTop (fun n => u n x)

lemma representative (hn : volume D = 0)
    (ha : ∀ᵐ x ∂volume, x ∈ I → Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂volume, x ∈ I → chosen u D x = f x := by
  have hd : ∀ᵐ x ∂volume, x ∉ D := by
    rw [ae_iff]
    apply measure_mono_null _ hn
    exact fun _ hx => not_not.mp hx
  filter_upwards [ha, hd] with x hx hdx hi
  simpa only [chosen, if_neg hdx] using (hx hi).limUnder_eq

lemma uniform_chosen (hA : A ⊆ I \ D) (hc : UniformCauchySeqOn u atTop A) :
    TendstoUniformlyOn u (chosen u D) atTop A := by
  apply hc.tendstoUniformlyOn_of_tendsto
  intro x hx
  rw [chosen, if_neg (hA hx).2]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hx))

lemma outside_bad (r : ℕ → ℕ) :
    TendstoUniformlyOn u g atTop (I \ bad I u g r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (r k)] with i hi x hx
  rw [dist_comm, Real.dist_eq]
  apply lt_trans _ (show tol k < ε from hk)
  exact lt_of_not_ge fun h => hx.2 (mem_iUnion.mpr ⟨k, hx.1, i, hi, h⟩)

lemma forced (hD : D ⊆ I) (r : ℕ → ℕ) :
    D ⊆ bad I u (chosen u D) r := by
  intro x hx
  by_contra h
  have ht := (outside_bad (I := I) (u := u) (g := chosen u D) r).tendsto_at
    (show x ∈ I \ bad I u (chosen u D) r from ⟨hD hx, h⟩)
  have he := ht.limUnder_eq
  rw [chosen, if_pos hx] at he
  linarith

lemma small_exception (hi : MeasurableSet I) (hv : volume I ≠ ∞)
    (hu : ∀ n, StronglyMeasurable (u n)) (hf : StronglyMeasurable f)
    (ha : ∀ᵐ x ∂volume, x ∈ I → Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hg : ∀ᵐ x ∂volume, x ∈ I → g x = f x) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : Set ℝ, volume t < ENNReal.ofReal ε ∧ TendstoUniformlyOn u g atTop (I \ t) := by
  obtain ⟨s, _, _, hs, ht⟩ :=
    tendstoUniformlyOn_of_ae_tendsto hu hf hi hv ha (half_pos hε)
  let N := {x | ¬ (x ∈ I → g x = f x)}
  have hn : volume N = 0 := ae_iff.mp hg
  refine ⟨s ∪ N, ?_, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · apply lt_of_le_of_lt (measure_union_le s N)
    rw [hn, add_zero]
    exact lt_of_le_of_lt hs ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  · intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht δ hδ] with i h x hx
    have he : g x = f x :=
      (not_not.mp (show ¬ ¬ (x ∈ I → g x = f x) from fun t => hx.2 (Or.inr t))) hx.1
    rw [he]
    exact h x ⟨hx.1, fun t => hx.2 (Or.inl t)⟩
end

section
variable {I D : Set ℝ} {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

lemma raw_iff (hi : MeasurableSet I) (hv : volume I ≠ ∞) (hD : D ⊆ I)
    (hu : ∀ n, StronglyMeasurable (u n)) (hf : StronglyMeasurable f)
    (ha : ∀ᵐ x ∂volume, x ∈ I → Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Raw I u f D ↔ volume D = 0 ∧ ∃ A : ℕ → Set ℝ, Monotone A ∧
      (⋃ m, A m) = I \ D ∧ ∀ m, UniformCauchySeqOn u atTop (A m) := by
  constructor
  · rintro ⟨g, _, r, hr, hv', he⟩
    have hsub (m) : D ⊆ bad I u g (r m) := he ▸ iInter_subset (fun j => bad I u g (r j)) m
    refine ⟨?_, fun m => I \ bad I u g (r m), ?_, ?_,
      fun m => (outside_bad (r m)).uniformCauchySeqOn⟩
    · apply le_antisymm _ bot_le
      exact ge_of_tendsto tol_zero (Eventually.of_forall fun m =>
        (measure_mono (hsub m)).trans (hv' m).1.le)
    · exact fun _ _ h _ hx => ⟨hx.1, fun ht => hx.2 (hr h ht)⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨m, hm⟩ := mem_iUnion.mp hx
        exact ⟨hm.1, fun h => hm.2 (hsub m h)⟩
      · intro hx
        by_contra h
        apply hx.2
        rw [← he]
        exact mem_iInter.mpr fun m => by
          by_contra hn
          exact h (mem_iUnion.mpr ⟨m, hx.1, hn⟩)
  · rintro ⟨hn, A, _, he, hc⟩
    let g := chosen u D
    have hg : ∀ᵐ x ∂volume, x ∈ I → g x = f x := representative hn ha
    have hs (m) : A m ⊆ I \ D := he ▸ subset_iUnion A m
    have ht (m) : TendstoUniformlyOn u g atTop (A m) := uniform_chosen (hs m) (hc m)
    have small := small_exception hi hv hu hf ha hg
    choose s hvs hts using fun m => small (tol m) (tol_pos m)
    choose t hvt htt using fun (m k : ℕ) =>
      small (tol m / 2^(k+1)) (div_pos (tol_pos m) (by positivity))
    have cut (m k : ℕ) : ∃ N : ℕ, ∀ i ≥ N, ∀ x ∈ I, tol k ≤ |u i x - g x| →
        x ∉ A m ∧ x ∈ s m ∧ x ∈ t m k := by
      have h1 := Metric.tendstoUniformlyOn_iff.mp (ht m) (tol k) (tol_pos k)
      have h2 := Metric.tendstoUniformlyOn_iff.mp (hts m) (tol k) (tol_pos k)
      have h3 := Metric.tendstoUniformlyOn_iff.mp (htt m k) (tol k) (tol_pos k)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (h2.and h3))
      refine ⟨N, ?_⟩
      intro i hi' x hx hb
      have hb' : ¬ dist (g x) (u i x) < tol k := by
        rw [dist_comm, Real.dist_eq]
        exact not_lt.mpr hb
      obtain ⟨hA, hS, hT⟩ := hN i hi'
      exact ⟨fun h => hb' (hA x h), Classical.byContradiction fun h => hb' (hS x ⟨hx, h⟩),
        Classical.byContradiction fun h => hb' (hT x ⟨hx, h⟩)⟩
    choose N hN using cut
    let r := fun m k => (Finset.range (m+1)).sup fun j => N j k
    have hr (m k) : N m k ≤ r m k :=
      Finset.le_sup (f := fun j => N j k) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have incl (m k x) (hx : x ∈ tail I u g k (r m k)) :
        x ∉ A m ∧ x ∈ s m ∧ x ∈ t m k := by
      obtain ⟨hI, i, hi', hb⟩ := hx
      exact hN m k i ((hr m k).trans hi') x hI hb
    have cover (m x) (hx : x ∈ bad I u g (r m)) :
        x ∈ I ∧ x ∉ A m ∧ x ∈ s m := by
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact ⟨hk.1, (incl m k x hk).1, (incl m k x hk).2.1⟩
    refine ⟨g, hg, r, ?_, ?_, ?_⟩
    · intro m n hmn x hx
      obtain ⟨k, hI, i, hni, hb⟩ := mem_iUnion.mp hx
      have hl : r m k ≤ r n k := by
        apply Finset.sup_le
        intro j hj
        exact Finset.le_sup (f := fun l => N l k)
          (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (Nat.succ_le_succ hmn)))
      exact mem_iUnion.mpr ⟨k, hI, i, hl.trans hni, hb⟩
    · intro m
      exact ⟨lt_of_le_of_lt (measure_mono (fun x hx => (cover m x hx).2.2)) (hvs m),
        fun k => lt_of_le_of_lt (measure_mono (fun x hx => (incl m k x hx).2.2)) (hvt m k)⟩
    · ext x
      constructor
      · intro hx
        have hh := fun m => cover m x (mem_iInter.mp hx m)
        by_contra ho
        have ht' : x ∈ ⋃ m, A m := by rw [he]; exact ⟨(hh 0).1, ho⟩
        obtain ⟨m, hm⟩ := mem_iUnion.mp ht'
        exact (hh m).2.1 hm
      · exact fun hx => mem_iInter.mpr fun m => forced hD (r m) hx
end

section
variable {a b : ℝ} {D : Set ℝ} {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

lemma closed_iff (hD : D ⊆ Icc a b) (hd : IsDiscrete D)
    (ha : ∀ᵐ x ∂volume, x ∈ Icc a b → Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    ClosedExceptions (Icc a b) u f D ↔
      D.Finite ∧ ∀ K ⊆ Icc a b \ D, IsCompact K → UniformCauchySeqOn u atTop K := by
  constructor
  · rintro ⟨g, _, E, he, hs, hi, _⟩
    have hc : IsClosed D := hi ▸ isClosed_iInter (fun m => (hs m).2.1)
    have hk : IsCompact D := by
      simpa only [inter_eq_self_of_subset_right hD] using
        (show IsCompact (Icc a b ∩ D) from isCompact_Icc.inter_right hc)
    refine ⟨hk.finite hd, ?_⟩
    intro K hK hkc
    have cover : K ⊆ ⋃ m, (E m)ᶜ := by
      intro x hx
      by_contra h
      apply (hK hx).2
      rw [← hi]
      exact mem_iInter.mpr fun m => by
        by_contra hn
        exact h (mem_iUnion.mpr ⟨m, hn⟩)
    have hm : Monotone (fun m => (E m)ᶜ) :=
      fun _ _ hij => compl_subset_compl.mpr (he hij)
    obtain ⟨m, hm'⟩ := hkc.elim_directed_cover (fun m => (E m)ᶜ)
      (fun m => (hs m).2.1.isOpen_compl) cover hm.directed_le
    exact (hs m).2.2.uniformCauchySeqOn.mono fun x hx => ⟨(hK hx).1, hm' hx⟩
  · rintro ⟨hf, hK⟩
    let E := fun n => Icc a b ∩ Metric.cthickening (tol n) D
    have hn : volume D = 0 := hf.measure_zero volume
    have hE : Antitone E := by
      intro i j hij x hx
      have ht : tol j ≤ tol i :=
        one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl)
      exact ⟨hx.1, Metric.cthickening_mono ht D hx.2⟩
    have hc (m) : IsClosed (E m) := isClosed_Icc.inter Metric.isClosed_cthickening
    have hi : (⋂ m, E m) = D := by
      ext x
      constructor
      · intro hx
        have hh : Metric.infEDist x D ≤ ENNReal.ofReal 0 := by
          rw [ENNReal.ofReal_zero]
          exact ge_of_tendsto tol_zero (Eventually.of_forall fun m =>
            Metric.mem_cthickening_iff.mp ((mem_iInter.mp hx m).2))
        have hx' := Metric.mem_cthickening_iff.mpr hh
        rwa [Metric.cthickening_zero, hf.isClosed.closure_eq] at hx'
      · intro hx
        exact mem_iInter.mpr fun m =>
          ⟨hD hx, Metric.thickening_subset_cthickening _ D
            (Metric.self_subset_thickening (tol_pos m) D hx)⟩
    refine ⟨chosen u D, representative hn ha, E, hE, ?_, hi, ?_, ?_⟩
    · intro m
      let U := Metric.thickening (tol m) D
      have hdU : D ⊆ U := Metric.self_subset_thickening (tol_pos m) D
      have hsub : Icc a b \ U ⊆ Icc a b \ D :=
        fun _ hx => ⟨hx.1, fun h => hx.2 (hdU h)⟩
      have ht := uniform_chosen hsub (hK _ hsub (isCompact_Icc.diff Metric.isOpen_thickening))
      refine ⟨inter_subset_left, hc m, ht.mono ?_⟩
      exact fun x hx => ⟨hx.1, fun h => hx.2
        ⟨hx.1, Metric.thickening_subset_cthickening _ D h⟩⟩
    · have hv : volume (E 0) < ∞ :=
        lt_of_le_of_lt (measure_mono inter_subset_left) isCompact_Icc.measure_lt_top
      have ht := tendsto_measure_iInter_atTop
        (fun m => (hc m).measurableSet.nullMeasurableSet) hE ⟨0, hv.ne⟩
      rw [hi, hn] at ht
      exact ht
    · intro p hp m
      unfold E
      rw [hp, Metric.cthickening_singleton p (tol_pos m).le, Real.closedBall_eq_Icc,
        Icc_inter_Icc]
      exact ⟨_, _, rfl⟩
end

section
variable {I D B : Set ℝ} {u : ℕ → ℝ → ℝ} {f g h : ℝ → ℝ}

lemma change_fits {m k i : ℕ} (hn : volume D = 0) (hd : D ⊆ B)
    (he : ∀ x ∈ I \ D, g x = h x) (hs : fits I u g m k B i) :
    fits I u h m k B i := by
  have sub : tail I u h k i ⊆ tail I u g k i ∪ D := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inr hxD
    obtain ⟨hi, n, hn', ht⟩ := hx
    rw [← he x ⟨hi, hxD⟩] at ht
    exact Or.inl ⟨hi, n, hn', ht⟩
  refine ⟨sub.trans (union_subset hs.1 hd), ?_⟩
  apply lt_of_le_of_lt ((measure_mono sub).trans (measure_union_le _ _))
  rw [hn, add_zero]
  exact hs.2

/-- A decreasing family can be prescribed exactly. The separate smallness
bound on its members is already a condition on the input family. -/
lemma realizes_iff (hi : MeasurableSet I) (hv : volume I ≠ ∞) (hD : D ⊆ I)
    (hu : ∀ n, StronglyMeasurable (u n)) (hf : StronglyMeasurable f)
    (ha : ∀ᵐ x ∂volume, x ∈ I → Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hn : volume D = 0) (E : ℕ → Set ℝ) (hE : (⋂ m, E m) = D) :
    Realizes I u f E ↔ Reachable I u D E := by
  classical
  have sub (m) : D ⊆ E m := hE ▸ iInter_subset E m
  constructor
  · rintro ⟨g, _, r, hr⟩
    have ht (m) : TendstoUniformlyOn u g atTop (I \ E m) := by
      rw [← (hr m).1]
      exact outside_bad (r m)
    have he (x) (hx : x ∈ I \ D) : g x = pointLimit u x := by
      have ho : ∃ m, x ∉ E m := by
        by_contra h
        apply hx.2
        rw [← hE]
        exact mem_iInter.mpr fun m => Classical.byContradiction fun hh => h ⟨m, hh⟩
      obtain ⟨m, hm⟩ := ho
      exact ((ht m).tendsto_at (show x ∈ I \ E m from ⟨hx.1, hm⟩)).limUnder_eq.symm
    intro m
    refine ⟨(ht m).uniformCauchySeqOn, ?_⟩
    intro x hx
    have hb : x ∈ bad I u g (r m) := (hr m).1.symm ▸ hx.1
    obtain ⟨k, hi', j, hj, hj'⟩ := mem_iUnion.mp hb
    rw [he x ⟨hi', hx.2⟩] at hj'
    refine ⟨k, r m k, ⟨hi', j, hj, hj'⟩, change_fits hn (sub m) he ⟨?_, (hr m).2 k⟩⟩
    rw [← (hr m).1]
    exact subset_iUnion (fun l => tail I u g l (r m l)) k
  · intro hr
    let g := chosen u D
    have hg : ∀ᵐ x ∂volume, x ∈ I → g x = f x := representative hn ha
    have he (x) (hx : x ∈ I \ D) : pointLimit u x = g x := by
      unfold g chosen
      rw [if_neg hx.2]
      rfl
    have can (m k : ℕ) : ∃ i, fits I u g m k (E m) i := by
      obtain ⟨s, hs, ht⟩ := small_exception hi hv hu hf ha hg
        (tol m / 2^(k+1)) (div_pos (tol_pos m) (by positivity))
      have ht' : TendstoUniformlyOn u g atTop (I \ E m) :=
        uniform_chosen (fun _ hx => ⟨hx.1, fun h => hx.2 (sub m h)⟩) (hr m).1
      obtain ⟨i, hi'⟩ := eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp ht (tol k) (tol_pos k)).and
          (Metric.tendstoUniformlyOn_iff.mp ht' (tol k) (tol_pos k)))
      have both : tail I u g k i ⊆ s ∩ E m := by
        rintro x ⟨hx, j, hj, hb⟩
        have hx' : ¬ dist (g x) (u j x) < tol k := by
          rw [dist_comm, Real.dist_eq]
          exact not_lt.mpr hb
        exact ⟨Classical.byContradiction fun h => hx' ((hi' j hj).1 x ⟨hx, h⟩),
          Classical.byContradiction fun h => hx' ((hi' j hj).2 x ⟨hx, h⟩)⟩
      exact ⟨i, both.trans inter_subset_right,
        lt_of_le_of_lt (measure_mono (both.trans inter_subset_left)) hs⟩
    let r := fun m k => Nat.find (can m k)
    have hs (m k) : fits I u g m k (E m) (r m k) := Nat.find_spec (can m k)
    refine ⟨g, hg, r, fun m => ⟨?_, fun k => (hs m k).2⟩⟩
    apply Subset.antisymm (iUnion_subset fun k => (hs m k).1)
    intro x hx
    by_cases hd : x ∈ D
    · exact forced hD (r m) hd
    obtain ⟨k, i, ⟨hI, j, hj, hb⟩, ht⟩ := (hr m).2 x ⟨hx, hd⟩
    have hl : r m k ≤ i := Nat.find_min' (can m k) (change_fits hn (sub m) he ht)
    rw [he x ⟨hI, hd⟩] at hb
    exact mem_iUnion.mpr ⟨k, hI, j, hl.trans hj, hb⟩
end

end OMA.S_mo_65029
end

open OMA.S_mo_65029 in
theorem OMA.solution : type_of% @OMA.S_mo_65029.main := by
  intro a b u f D hu hf ha hD hd
  have hv : volume (Icc a b) ≠ ∞ := isCompact_Icc.measure_lt_top.ne
  exact ⟨raw_iff measurableSet_Icc hv hD hu hf ha, closed_iff hD hd ha,
    fun hn E _ he _ => realizes_iff measurableSet_Icc hv hD hu hf ha hn E he⟩
