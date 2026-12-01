import OMAStatements.S_mo_453229

/-!
Example. `X = ℝ` with the σ-algebra of meager-or-comeager sets, `Y = ℝ` with its Borel
σ-algebra, and `s = {(x, x) | 0 < x}`, whose projection is `A = (0, ∞)`.
* `ν` is the 0-1 measure on `X` (1 on comeager sets, 0 on meager sets). `A` is neither meager
  nor comeager, so it is not `ν`-null-measurable.
* For a finite measure `μ` on `X × Y`, the second marginal has countably many atoms, so there
  is a comeager Borel set `G` of marginal measure zero. With `g x = x` off `G` and `g x = -1`
  on `G`, the set `{p | g p.1 = p.2 ∧ 0 < p.2}` is measurable and differs from `s` inside the
  null set `Prod.snd ⁻¹' G`.
-/

namespace MO453229
open MeasureTheory Set

/-- The reals, carrying the σ-algebra of meager-or-comeager sets. -/
def RX : Type := ℝ

def toR : RX → ℝ := id

def Res (s : Set RX) : Prop := (toR '' s) ∈ residual ℝ

lemma Res.mono {s t : Set RX} (h : Res s) (hst : s ⊆ t) : Res t :=
  Filter.mem_of_superset h (image_mono hst)

lemma toR_image (s : Set RX) : toR '' s = (show Set ℝ from s) := by
  exact Set.image_id s

lemma Res.iInter {f : ℕ → Set RX} (h : ∀ i, Res (f i)) : Res (⋂ i, f i) := by
  have : toR '' (⋂ i, f i) = ⋂ i, toR '' (f i) := by
    simp only [toR_image]; rfl
  unfold Res
  rw [this]
  exact countable_iInter_mem.2 h

lemma Res.inter {s t : Set RX} (hs : Res s) (ht : Res t) : Res (s ∩ t) := by
  have : toR '' (s ∩ t) = toR '' s ∩ toR '' t := by
    simp only [toR_image]; rfl
  unfold Res
  rw [this]
  exact Filter.inter_mem hs ht

lemma Res.nonempty {s : Set RX} (h : Res s) : s.Nonempty := by
  have := (dense_of_mem_residual h).nonempty
  rw [toR_image] at this
  exact this

lemma not_res_empty : ¬ Res (∅ : Set RX) := fun h => by
  simpa using h.nonempty

instance mX : MeasurableSpace RX where
  MeasurableSet' s := Res s ∨ Res sᶜ
  measurableSet_empty := Or.inr (by
    rw [compl_empty]; unfold Res; rw [toR_image]; exact Filter.univ_mem)
  measurableSet_compl s hs := by
    rcases hs with h | h
    · exact Or.inr (by rwa [compl_compl])
    · exact Or.inl h
  measurableSet_iUnion f hf := by
    by_cases h : ∃ i, Res (f i)
    · obtain ⟨i, hi⟩ := h
      exact Or.inl (hi.mono (subset_iUnion f i))
    · right
      rw [compl_iUnion]
      exact Res.iInter fun i => (hf i).resolve_left (fun hi => h ⟨i, hi⟩)

lemma meas_iff (s : Set RX) : MeasurableSet s ↔ Res s ∨ Res sᶜ := Iff.rfl

open Classical in
noncomputable def ν : Measure RX :=
  Measure.ofMeasurable (fun s _ => if Res s then 1 else 0)
    (by simp [not_res_empty])
    (by
      intro f hf hd
      by_cases h : ∃ i, Res (f i)
      · obtain ⟨i, hi⟩ := h
        rw [if_pos (hi.mono (subset_iUnion f i)), tsum_eq_single i, if_pos hi]
        intro j hj
        rw [if_neg]
        intro hj'
        have := (hi.inter hj').nonempty
        rw [(hd hj.symm).inter_eq] at this
        exact not_nonempty_empty this
      · have h1 : ∀ i, ¬ Res (f i) := fun i hi => h ⟨i, hi⟩
        have h2 : ¬ Res (⋃ i, f i) := by
          intro hu
          have h3 : Res (⋃ i, f i)ᶜ := by
            rw [compl_iUnion]
            exact Res.iInter fun i => (hf i).resolve_left (h1 i)
          have := (hu.inter h3).nonempty
          rw [inter_compl_self] at this
          exact not_nonempty_empty this
        simp [h1, h2])

open Classical in
lemma ν_apply {s : Set RX} (hs : MeasurableSet s) : ν s = if Res s then 1 else 0 := by
  classical
  unfold ν
  rw [Measure.ofMeasurable_apply s hs]

instance : IsFiniteMeasure ν := ⟨by
  rw [ν_apply MeasurableSet.univ]; split_ifs <;> simp⟩

def A : Set RX := {x | 0 < toR x}

lemma not_res_of_subset_A {s : Set RX} (hs : s ⊆ A) : ¬ Res s := by
  intro h
  obtain ⟨x, hx, hx'⟩ := (dense_of_mem_residual h).inter_open_nonempty (Iio (0:ℝ)) isOpen_Iio
    ⟨-1, by norm_num⟩
  obtain ⟨y, hy, rfl⟩ := hx'
  have := hs hy
  simp only [A, mem_ofPred_eq] at this
  simp only [mem_Iio] at hx
  linarith

lemma not_res_of_subset_Ac {s : Set RX} (hs : s ⊆ Aᶜ) : ¬ Res s := by
  intro h
  obtain ⟨x, hx, hx'⟩ := (dense_of_mem_residual h).inter_open_nonempty (Ioi (0:ℝ)) isOpen_Ioi
    ⟨1, by norm_num⟩
  obtain ⟨y, hy, rfl⟩ := hx'
  exact hs hy hx

lemma A_not_nullMeasurable : ¬ NullMeasurableSet A ν := by
  intro h
  obtain ⟨t, htA, ht, hte⟩ := h.exists_measurable_superset_ae_eq
  obtain ⟨u, huA, hu, hue⟩ := h.exists_measurable_subset_ae_eq
  have h0 : ν (t \ u) = 0 := ae_le_set.1 (hte.trans hue.symm).le
  rw [ν_apply (ht.diff hu)] at h0
  have h1 : Res t := ht.resolve_right (not_res_of_subset_Ac (compl_subset_compl.2 htA))
  have h2 : Res uᶜ := hu.resolve_left (not_res_of_subset_A huA)
  have : Res (t \ u) := h1.inter h2
  simp [this] at h0

def s : Set (RX × ℝ) := {p | 0 < p.2 ∧ toR p.1 = p.2}

lemma fst_image_s : Prod.fst '' s = A := by
  ext x
  simp only [mem_image, s, mem_ofPred_eq, A, Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro h; exact ⟨toR x, h, rfl⟩

open Classical in
noncomputable def g (G : Set ℝ) (x : RX) : ℝ := if toR x ∈ G then -1 else toR x

lemma g_measurable {G : Set ℝ} (hG : G ∈ residual ℝ) : Measurable (g G) := by
  intro B _
  have hres : ∀ S : Set RX, {x | toR x ∈ G} ⊆ S → Res S := by
    intro S hS
    refine Filter.mem_of_superset hG ?_
    intro y hy
    exact ⟨y, hS hy, rfl⟩
  by_cases h : (-1 : ℝ) ∈ B
  · left
    apply hres
    intro x hx
    simp only [mem_ofPred_eq] at hx
    simp [g, hx, h]
  · right
    apply hres
    intro x hx
    simp only [mem_ofPred_eq] at hx
    simp [g, hx, h]

lemma exists_null_residual (lam : Measure ℝ) [IsFiniteMeasure lam] :
    ∃ G : Set ℝ, G ∈ residual ℝ ∧ MeasurableSet G ∧ lam G = 0 := by
  have hT : Set.Countable {t : ℝ | 0 < lam {a : ℝ | a = t}} :=
    Measure.countable_meas_level_set_pos (μ := lam) (g := id) measurable_id
  obtain ⟨D, hDT, hDc, hDd⟩ := (hT.dense_compl ℝ).exists_countable_dense_subset
  have hD0 : lam D = 0 := by
    rw [← biUnion_of_singleton D, measure_biUnion_null_iff hDc]
    intro x hx
    have := hDT hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at this
    simpa using this
  have hU : ∀ n : ℕ, ∃ U, U ⊇ D ∧ IsOpen U ∧ lam U < (n : ENNReal)⁻¹ := fun n =>
    D.exists_isOpen_lt_of_lt _ (by rw [hD0]; exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose U hUD hUo hUlt using hU
  refine ⟨⋂ n, U n, ?_, ?_, ?_⟩
  · exact countable_iInter_mem.2 fun n => residual_of_dense_open (hUo n) (hDd.mono (hUD n))
  · exact MeasurableSet.iInter fun n => (hUo n).measurableSet
  · by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
    exact lt_irrefl _ (((measure_mono (iInter_subset U n)).trans_lt (hUlt n)).trans hn)

lemma s_nullMeasurable (μ : Measure (RX × ℝ)) [IsFiniteMeasure μ] : NullMeasurableSet s μ := by
  obtain ⟨G, hGr, hGm, hG0⟩ := exists_null_residual (μ.map Prod.snd)
  have hg := g_measurable hGr
  have ht : MeasurableSet {p : RX × ℝ | g G p.1 = p.2 ∧ 0 < p.2} :=
    (measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hnull : μ (Prod.snd ⁻¹' G) = 0 := by
    rwa [Measure.map_apply measurable_snd hGm] at hG0
  have hsub : s ⊆ {p : RX × ℝ | g G p.1 = p.2 ∧ 0 < p.2} ∪ Prod.snd ⁻¹' G := by
    rintro ⟨x, y⟩ ⟨hy, hxy⟩
    simp only [] at hy hxy
    by_cases hx : toR x ∈ G
    · right; simpa [← hxy] using hx
    · left; exact ⟨by show g G x = y; unfold g; rw [if_neg hx]; exact hxy, hy⟩
  have hsup : {p : RX × ℝ | g G p.1 = p.2 ∧ 0 < p.2} ⊆ s := by
    rintro ⟨x, y⟩ ⟨hxy, hy⟩
    simp only [] at hy hxy
    refine ⟨hy, ?_⟩
    by_cases hx : toR x ∈ G
    · unfold g at hxy; rw [if_pos hx] at hxy; linarith
    · unfold g at hxy; rw [if_neg hx] at hxy; exact hxy
  have : s = {p : RX × ℝ | g G p.1 = p.2 ∧ 0 < p.2} ∪ (s ∩ Prod.snd ⁻¹' G) := by
    apply Subset.antisymm
    · intro p hp
      rcases hsub hp with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hp, h⟩
    · exact union_subset hsup inter_subset_left
  rw [this]
  exact ht.nullMeasurableSet.union
    (NullMeasurableSet.of_null (measure_mono_null inter_subset_right hnull))

end MO453229

theorem OMA.solution : type_of% @OMA.S_mo_453229.main := by
  refine ⟨MO453229.RX, ℝ, MO453229.mX, inferInstance, ?_⟩
  refine ⟨inferInstance, MO453229.s, fun μ hμ => MO453229.s_nullMeasurable μ, fun h => ?_⟩
  have := h MO453229.ν inferInstance
  rw [MO453229.fst_image_s] at this
  exact MO453229.A_not_nullMeasurable this
