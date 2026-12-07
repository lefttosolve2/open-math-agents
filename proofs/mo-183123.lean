import OMAStatements.S_mo_183123

/-!
# Counterexample to pointwise rectangular approximation for Borel functions on G × G

We instantiate `G = Multiplicative ℝ` and `B = ℝ`, and take `f` to be the indicator of
`{(x, y) | toAdd x - toAdd y ∈ ℚ}`. Every Borel subset of `ℝ` has the Baire property
(differs from an open set by a meager set). Removing a countable `ℚ`-invariant meager set
`M` forces every finite sum of Borel rectangles to be locally constant on `Mᶜ × Mᶜ`.
By the Baire category theorem on `ℝ × ℝ`, the limit function `f` would have to vary by at
most `1/2` on a comeager subset of some nonempty open rectangle `I × J`, contradicting
the density of both `{(x, y) | x - y ∈ ℚ}` and `{(x, y) | x - y ∉ ℚ}` inside `(I \ M) × (J \ M)`.
-/

namespace OMA.P_mo_183123

open Filter MeasureTheory TopologicalSpace
open scoped Topology

def IsMeager (M : Set ℝ) : Prop :=
  ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n) ∧ interior (F n) = ∅) ∧ M ⊆ ⋃ n, F n

lemma meager_empty : IsMeager ∅ :=
  ⟨fun _ => ∅, fun _ => ⟨isClosed_empty, interior_empty⟩, Set.empty_subset _⟩

lemma meager_subset {M₁ M₂ : Set ℝ} (h : M₁ ⊆ M₂) (hM : IsMeager M₂) : IsMeager M₁ := by
  obtain ⟨F, hF, hsub⟩ := hM
  exact ⟨F, hF, h.trans hsub⟩

lemma meager_iUnion {ι : Type*} [Countable ι] (M : ι → Set ℝ)
    (hM : ∀ i, IsMeager (M i)) : IsMeager (⋃ i, M i) := by
  classical
  choose F hF hsub using hM
  have : Countable (ι × ℕ) := inferInstance
  let enc := Encodable.ofCountable (ι × ℕ)
  let seq : ℕ → Set ℝ := fun k => match enc.decode k with
    | some p => F p.1 p.2
    | none => ∅
  refine ⟨seq, ?_, ?_⟩
  · intro k
    dsimp only [seq]
    cases hk : enc.decode k with
    | none => exact ⟨isClosed_empty, interior_empty⟩
    | some p => exact hF p.1 p.2
  · intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hsub i hi)
    refine ⟨enc.encode (i, n), ?_⟩
    dsimp only [seq]
    rw [Encodable.encodek]
    exact hn

lemma meager_union {M₁ M₂ : Set ℝ} (h₁ : IsMeager M₁) (h₂ : IsMeager M₂) :
    IsMeager (M₁ ∪ M₂) := by
  rw [Set.union_eq_iUnion]
  exact meager_iUnion (fun b : Bool => bif b then M₁ else M₂) (fun b => by cases b <;> assumption)

lemma meager_frontier_of_isOpen {U : Set ℝ} (hU : IsOpen U) : IsMeager (closure U \ U) := by
  refine ⟨fun _ => closure U \ U, fun _ => ⟨isClosed_closure.sdiff hU, ?_⟩,
    Set.subset_iUnion (fun _ : ℕ => closure U \ U) 0⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx_cl : x ∈ closure U := (interior_subset hx).1
  obtain ⟨y, hy_int, hyU⟩ := (mem_closure_iff.mp hx_cl) _ isOpen_interior hx
  exact (interior_subset hy_int).2 hyU

lemma hasBaireProperty_of_borel (s : Set ℝ) (hs : @MeasurableSet ℝ (borel ℝ) s) :
    ∃ U : Set ℝ, IsOpen U ∧ IsMeager (symmDiff s U) := by
  let P : (t : Set ℝ) → @MeasurableSet ℝ (borel ℝ) t → Prop :=
    fun t _ => ∃ U : Set ℝ, IsOpen U ∧ IsMeager (symmDiff t U)
  refine @MeasurableSpace.generateFrom_induction ℝ {t : Set ℝ | IsOpen t} P
    (fun t ht _ => ⟨t, ht, by simp [meager_empty]⟩)
    ⟨∅, isOpen_empty, by simp [meager_empty]⟩ ?_ ?_ s hs
  · rintro t _ ⟨U, hU, hM⟩
    refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl, ?_⟩
    refine meager_subset ?_ (meager_union hM (meager_frontier_of_isOpen hU))
    intro x hx
    rcases hx with ⟨hxt, hxcU⟩ | ⟨hxcU, hxt⟩
    · simp only [Set.mem_compl_iff, not_not] at hxcU
      by_cases hxU : x ∈ U
      · exact Or.inl (Or.inr ⟨hxU, hxt⟩)
      · exact Or.inr ⟨hxcU, hxU⟩
    · have hxU : x ∉ U := fun h => hxcU (subset_closure h)
      exact Or.inl (Or.inl ⟨not_not.mp hxt, hxU⟩)
  · intro seq _ hseq
    choose U hU hM using hseq
    refine ⟨⋃ n, U n, isOpen_iUnion hU, meager_subset ?_ (meager_iUnion _ hM)⟩
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨⟨n, hxn⟩, hnot⟩ | ⟨⟨n, hxn⟩, hnot⟩
    · exact ⟨n, Or.inl ⟨hxn, fun h => hnot ⟨n, h⟩⟩⟩
    · exact ⟨n, Or.inr ⟨hxn, fun h => hnot ⟨n, h⟩⟩⟩

lemma meager_preimage_sub (M : Set ℝ) (q : ℝ) (hM : IsMeager M) :
    IsMeager ((fun x : ℝ => x - q) ⁻¹' M) := by
  obtain ⟨F, hF, hsub⟩ := hM
  refine ⟨fun n => (fun x : ℝ => x - q) ⁻¹' (F n), fun n => ?_, ?_⟩
  · refine ⟨(hF n).1.preimage (continuous_id.sub continuous_const), ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    let W := (fun y : ℝ => y + q) ⁻¹' interior ((fun z : ℝ => z - q) ⁻¹' (F n))
    have hW_open : IsOpen W := isOpen_interior.preimage (continuous_id.add continuous_const)
    have hW_sub : W ⊆ F n := by
      intro y hy
      have := interior_subset hy
      simpa [W] using this
    have hx_mem : x - q ∈ W := by simpa [W] using hx
    have h_int : x - q ∈ interior (F n) := interior_maximal hW_sub hW_open hx_mem
    rw [(hF n).2] at h_int
    exact h_int
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hsub hx)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

lemma meager_rat_singleton_Union (y : ℝ) :
    IsMeager (⋃ q : ℚ, ({y + (q : ℝ)} : Set ℝ)) :=
  meager_iUnion (fun q : ℚ => ({y + (q : ℝ)} : Set ℝ)) fun q =>
    ⟨fun _ => {y + (q : ℝ)}, fun _ => ⟨isClosed_singleton, by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx_eq : x = y + (q : ℝ) := Set.mem_singleton_iff.mp (interior_subset hx)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have h1 : x + δ / 2 ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        simp only [add_sub_cancel_left]
        rw [abs_of_pos (half_pos hδ)]
        linarith
      have h2 : x + δ / 2 = y + (q : ℝ) :=
        Set.mem_singleton_iff.mp (interior_subset (hball h1))
      linarith⟩, Set.subset_iUnion (fun _ : ℕ => ({y + (q : ℝ)} : Set ℝ)) 0⟩

lemma dense_compl_of_meager {M : Set ℝ} (hM : IsMeager M) : Dense Mᶜ := by
  obtain ⟨F, hF, hsub⟩ := hM
  have h_compl : (⋂ n, (F n)ᶜ) ⊆ Mᶜ := fun x hx hMx =>
    let ⟨n, hn⟩ := Set.mem_iUnion.mp (hsub hMx)
    (Set.mem_iInter.mp hx n) hn
  refine Dense.mono h_compl ?_
  refine BaireSpace.baire_property (fun n => (F n)ᶜ)
    (fun n => (hF n).1.isOpen_compl) ?_
  intro n
  refine dense_iff_inter_open.mpr fun U hU ⟨x, hx⟩ => ?_
  by_contra h_empty
  have hsubU : U ⊆ F n := fun z hz => by
    by_contra hzn
    exact h_empty ⟨z, hz, hzn⟩
  have hx_int : x ∈ interior (F n) := interior_maximal hsubU hU hx
  rw [(hF n).2] at hx_int
  exact hx_int

end OMA.P_mo_183123

open OMA.P_mo_183123 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_183123.main) := by
  classical
  intro H
  let S : Set (ℝ × ℝ) := {p | ∃ q : ℚ, p.1 - p.2 = (q : ℝ)}
  let SG : Set (Multiplicative ℝ × Multiplicative ℝ) :=
    {p | ∃ q : ℚ, p.1.toAdd - p.2.toAdd = (q : ℝ)}
  let f : Multiplicative ℝ × Multiplicative ℝ → ℝ := SG.indicator (fun _ => (1 : ℝ))
  have hf_meas : @Measurable (Multiplicative ℝ × Multiplicative ℝ) ℝ
      (borel (Multiplicative ℝ × Multiplicative ℝ)) (borel ℝ) f := by
    let _ : MeasurableSpace (Multiplicative ℝ × Multiplicative ℝ) :=
      borel (Multiplicative ℝ × Multiplicative ℝ)
    let _ : MeasurableSpace ℝ := borel ℝ
    have hSG : MeasurableSet SG := by
      have h_eq : SG = ⋃ q : ℚ, {p : Multiplicative ℝ × Multiplicative ℝ |
          p.1.toAdd - p.2.toAdd = (q : ℝ)} := by
        ext p; simp [SG]
      rw [h_eq]
      refine MeasurableSet.iUnion fun q => ?_
      have hcont : Continuous (fun p : Multiplicative ℝ × Multiplicative ℝ =>
          p.1.toAdd - p.2.toAdd) :=
        (continuous_id.comp continuous_fst).sub (continuous_id.comp continuous_snd)
      exact (MeasurableSpace.measurableSet_generateFrom
        (isClosed_eq hcont continuous_const).isOpen_compl).of_compl
    exact measurable_const.indicator hSG
  obtain ⟨m, E, F, b, hEF_meas, htend⟩ := H (Multiplicative ℝ) ℝ f hf_meas
  let E' : (n : ℕ) → Fin (m n) → Set ℝ := fun n k => Multiplicative.ofAdd ⁻¹' (E n k)
  let F' : (n : ℕ) → Fin (m n) → Set ℝ := fun n k => Multiplicative.ofAdd ⁻¹' (F n k)
  have hE'_meas : ∀ n k, @MeasurableSet ℝ (borel ℝ) (E' n k) := by
    intro n k
    have hcont : @Continuous ℝ (Multiplicative ℝ) _ _ Multiplicative.ofAdd := continuous_id
    exact hcont.borel_measurable (hEF_meas n k).1
  have hF'_meas : ∀ n k, @MeasurableSet ℝ (borel ℝ) (F' n k) := by
    intro n k
    have hcont : @Continuous ℝ (Multiplicative ℝ) _ _ Multiplicative.ofAdd := continuous_id
    exact hcont.borel_measurable (hEF_meas n k).2
  have hU_exists : ∀ p : Σ n, Fin (m n), ∃ U : Set ℝ, IsOpen U ∧ IsMeager (symmDiff (E' p.1 p.2) U) :=
    fun p => hasBaireProperty_of_borel (E' p.1 p.2) (hE'_meas p.1 p.2)
  have hV_exists : ∀ p : Σ n, Fin (m n), ∃ V : Set ℝ, IsOpen V ∧ IsMeager (symmDiff (F' p.1 p.2) V) :=
    fun p => hasBaireProperty_of_borel (F' p.1 p.2) (hF'_meas p.1 p.2)
  choose U hU_open hU_meag using hU_exists
  choose V hV_open hV_meag using hV_exists
  let M₀ : Set ℝ :=
    (⋃ p : Σ n, Fin (m n), symmDiff (E' p.1 p.2) (U p)) ∪
    (⋃ p : Σ n, Fin (m n), symmDiff (F' p.1 p.2) (V p)) ∪
    (⋃ p : Σ n, Fin (m n), closure (U p) \ U p) ∪
    (⋃ p : Σ n, Fin (m n), closure (V p) \ V p)
  have hM₀ : IsMeager M₀ :=
    meager_union (meager_union (meager_union
      (meager_iUnion _ hU_meag) (meager_iUnion _ hV_meag))
      (meager_iUnion _ fun p => meager_frontier_of_isOpen (hU_open p)))
      (meager_iUnion _ fun p => meager_frontier_of_isOpen (hV_open p))
  let M : Set ℝ := ⋃ q : ℚ, (fun x : ℝ => x - (q : ℝ)) ⁻¹' M₀
  have hM : IsMeager M := meager_iUnion _ fun q => meager_preimage_sub M₀ q hM₀
  have hM_copy := hM
  obtain ⟨K, hK, hM_sub⟩ := hM_copy
  let G₀ : Set ℝ := Mᶜ
  have hG₀_sub_M₀ : ∀ x ∈ G₀, x ∉ M₀ := by
    intro x hx hxM₀
    apply hx
    exact Set.mem_iUnion.mpr ⟨0, by simpa using hxM₀⟩
  have hG₀_rat : ∀ x ∈ G₀, ∀ q : ℚ, x + (q : ℝ) ∈ G₀ := by
    intro x hx q hxq
    apply hx
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hxq
    refine Set.mem_iUnion.mpr ⟨r - q, ?_⟩
    simpa [sub_eq_add_neg, add_assoc] using hr
  let σ : ℕ → ℝ × ℝ → ℝ := fun n p =>
    ∑ k : Fin (m n), (E' n k ×ˢ F' n k).indicator (fun _ => b n k) p
  have hσ_tendsto : ∀ p : ℝ × ℝ, Tendsto (fun n => σ n p) atTop (nhds (S.indicator (fun _ => (1 : ℝ)) p)) := by
    intro p
    have hp := htend (Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2)
    have h_eq : ∀ n, ∑ k : Fin (m n), (E n k ×ˢ F n k).indicator (fun _ => b n k)
        (Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2) = σ n p := by
      intro n
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Set.indicator_apply, Set.mem_prod, E', F', Set.mem_preimage]
    have hf_eq : f (Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2) =
        S.indicator (fun _ => (1 : ℝ)) p := by
      dsimp [f, SG, S]
      rfl
    simpa only [h_eq, hf_eq] using hp
  have hσ_loc_const : ∀ n : ℕ, ∀ p₀ ∈ G₀ ×ˢ G₀,
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ p₀ ∈ O ∧
        ∀ p ∈ O ∩ (G₀ ×ˢ G₀), σ n p = σ n p₀ := by
    intro n p₀ hp₀
    have hx₀_M₀ : p₀.1 ∉ M₀ := hG₀_sub_M₀ p₀.1 hp₀.1
    have hy₀_M₀ : p₀.2 ∉ M₀ := hG₀_sub_M₀ p₀.2 hp₀.2
    let I : Fin (m n) → Set ℝ := fun k =>
      if p₀.1 ∈ U ⟨n, k⟩ then U ⟨n, k⟩ else (closure (U ⟨n, k⟩))ᶜ
    let J : Fin (m n) → Set ℝ := fun k =>
      if p₀.2 ∈ V ⟨n, k⟩ then V ⟨n, k⟩ else (closure (V ⟨n, k⟩))ᶜ
    have hI_open : ∀ k, IsOpen (I k) := fun k => by
      dsimp only [I]; split_ifs
      · exact hU_open ⟨n, k⟩
      · exact isClosed_closure.isOpen_compl
    have hJ_open : ∀ k, IsOpen (J k) := fun k => by
      dsimp only [J]; split_ifs
      · exact hV_open ⟨n, k⟩
      · exact isClosed_closure.isOpen_compl
    have hx₀_I : ∀ k, p₀.1 ∈ I k := by
      intro k; dsimp only [I]; split_ifs with h
      · exact h
      · intro hcl
        apply hx₀_M₀
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨n, k⟩, hcl, h⟩))
    have hy₀_J : ∀ k, p₀.2 ∈ J k := by
      intro k; dsimp only [J]; split_ifs with h
      · exact h
      · intro hcl
        apply hy₀_M₀
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨n, k⟩, hcl, h⟩)
    refine ⟨(⋂ k, I k) ×ˢ (⋂ k, J k),
      (isOpen_iInter_of_finite hI_open).prod (isOpen_iInter_of_finite hJ_open),
      ⟨Set.mem_iInter.mpr hx₀_I, Set.mem_iInter.mpr hy₀_J⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨⟨hxI, hyJ⟩, hxG, hyG⟩
    have hx_M₀ : x ∉ M₀ := hG₀_sub_M₀ x hxG
    have hy_M₀ : y ∉ M₀ := hG₀_sub_M₀ y hyG
    dsimp only [σ]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hE_eq : x ∈ E' n k ↔ p₀.1 ∈ E' n k := by
      have hx_sym : x ∉ symmDiff (E' n k) (U ⟨n, k⟩) := fun h =>
        hx_M₀ (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨n, k⟩, h⟩))))
      have hx₀_sym : p₀.1 ∉ symmDiff (E' n k) (U ⟨n, k⟩) := fun h =>
        hx₀_M₀ (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨n, k⟩, h⟩))))
      have hx_U : x ∈ E' n k ↔ x ∈ U ⟨n, k⟩ := by
        constructor <;> intro hm
        · by_contra hn; exact hx_sym (Or.inl ⟨hm, hn⟩)
        · by_contra hn; exact hx_sym (Or.inr ⟨hm, hn⟩)
      have hx₀_U : p₀.1 ∈ E' n k ↔ p₀.1 ∈ U ⟨n, k⟩ := by
        constructor <;> intro hm
        · by_contra hn; exact hx₀_sym (Or.inl ⟨hm, hn⟩)
        · by_contra hn; exact hx₀_sym (Or.inr ⟨hm, hn⟩)
      rw [hx_U, hx₀_U]
      have hxk := Set.mem_iInter.mp hxI k
      dsimp only [I] at hxk
      split_ifs at hxk with h0
      · exact ⟨fun _ => h0, fun _ => hxk⟩
      · exact ⟨fun hxU => False.elim (hxk (subset_closure hxU)), fun h0' => False.elim (h0 h0')⟩
    have hF_eq : y ∈ F' n k ↔ p₀.2 ∈ F' n k := by
      have hy_sym : y ∉ symmDiff (F' n k) (V ⟨n, k⟩) := fun h =>
        hy_M₀ (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨n, k⟩, h⟩))))
      have hy₀_sym : p₀.2 ∉ symmDiff (F' n k) (V ⟨n, k⟩) := fun h =>
        hy₀_M₀ (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨n, k⟩, h⟩))))
      have hy_V : y ∈ F' n k ↔ y ∈ V ⟨n, k⟩ := by
        constructor <;> intro hm
        · by_contra hn; exact hy_sym (Or.inl ⟨hm, hn⟩)
        · by_contra hn; exact hy_sym (Or.inr ⟨hm, hn⟩)
      have hy₀_V : p₀.2 ∈ F' n k ↔ p₀.2 ∈ V ⟨n, k⟩ := by
        constructor <;> intro hm
        · by_contra hn; exact hy₀_sym (Or.inl ⟨hm, hn⟩)
        · by_contra hn; exact hy₀_sym (Or.inr ⟨hm, hn⟩)
      rw [hy_V, hy₀_V]
      have hyk := Set.mem_iInter.mp hyJ k
      dsimp only [J] at hyk
      split_ifs at hyk with h0
      · exact ⟨fun _ => h0, fun _ => hyk⟩
      · exact ⟨fun hyV => False.elim (hyk (subset_closure hyV)), fun h0' => False.elim (h0 h0')⟩
    simp only [Set.indicator_apply, Set.mem_prod]
    by_cases hmem : x ∈ E' n k ∧ y ∈ F' n k
    · have hmem₀ : p₀.1 ∈ E' n k ∧ p₀.2 ∈ F' n k := ⟨hE_eq.mp hmem.1, hF_eq.mp hmem.2⟩
      simp [hmem, hmem₀]
    · have hmem₀ : ¬ (p₀.1 ∈ E' n k ∧ p₀.2 ∈ F' n k) := fun h => hmem ⟨hE_eq.mpr h.1, hF_eq.mpr h.2⟩
      simp [hmem, hmem₀]
  let AN : ℕ → Set (ℝ × ℝ) := fun N =>
    {p ∈ G₀ ×ˢ G₀ | ∀ n, N ≤ n → |σ n p - σ N p| ≤ 1 / 4}
  let fam : ℕ ⊕ (ℕ ⊕ ℕ) → Set (ℝ × ℝ)
    | .inl N => closure (AN N)
    | .inr (.inl j) => K j ×ˢ Set.univ
    | .inr (.inr j) => Set.univ ×ˢ K j
  have hfam_closed : ∀ i, IsClosed (fam i) := by
    rintro (N | (j | j))
    · exact isClosed_closure
    · exact (hK j).1.prod isClosed_univ
    · exact isClosed_univ.prod (hK j).1
  have hfam_univ : (⋃ i, fam i) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    rintro ⟨x, y⟩
    by_cases hx : x ∈ M
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hM_sub hx)
      exact Set.mem_iUnion.mpr ⟨.inr (.inl j), hj, trivial⟩
    · by_cases hy : y ∈ M
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hM_sub hy)
        exact Set.mem_iUnion.mpr ⟨.inr (.inr j), trivial, hj⟩
      · have hconv := Metric.tendsto_atTop.mp (hσ_tendsto (x, y)) (1 / 8) (by norm_num)
        obtain ⟨N, hN⟩ := hconv
        refine Set.mem_iUnion.mpr ⟨.inl N, subset_closure ⟨⟨hx, hy⟩, fun n hn => ?_⟩⟩
        have hn1 := hN n hn
        have hN1 := hN N le_rfl
        rw [Real.dist_eq] at hn1 hN1
        have htri : |σ n (x, y) - σ N (x, y)| ≤
            |σ n (x, y) - S.indicator (fun _ => (1 : ℝ)) (x, y)| +
              |S.indicator (fun _ => (1 : ℝ)) (x, y) - σ N (x, y)| :=
          abs_sub_le _ _ _
        rw [abs_sub_comm (S.indicator _ _) (σ N _)] at htri
        linarith
  have hdense := dense_iUnion_interior_of_closed hfam_closed hfam_univ
  obtain ⟨q₀, hq₀⟩ := hdense.nonempty
  obtain ⟨idx, hq₀_int⟩ := Set.mem_iUnion.mp hq₀
  have hN_exists : ∃ N : ℕ, (interior (closure (AN N))).Nonempty := by
    rcases idx with N | (j | j)
    · exact ⟨N, q₀, hq₀_int⟩
    · have hemp : interior (K j ×ˢ (Set.univ : Set ℝ)) = ∅ := by
        rw [interior_prod_eq, (hK j).2, Set.empty_prod]
      rw [hemp] at hq₀_int
      exact False.elim hq₀_int
    · have hemp : interior ((Set.univ : Set ℝ) ×ˢ K j) = ∅ := by
        rw [interior_prod_eq, (hK j).2, Set.prod_empty]
      rw [hemp] at hq₀_int
      exact False.elim hq₀_int
  obtain ⟨N, hW_nonempty⟩ := hN_exists
  let W := interior (closure (AN N))
  have hG₀_dense : Dense G₀ := dense_compl_of_meager hM
  have hG₀_prod_dense : Dense (G₀ ×ˢ G₀) := hG₀_dense.prod hG₀_dense
  obtain ⟨p₀, hp₀W, hp₀G⟩ := hG₀_prod_dense.inter_open_nonempty W isOpen_interior hW_nonempty
  obtain ⟨O₀, hO₀_open, hp₀O₀, hO₀_const⟩ := hσ_loc_const N p₀ hp₀G
  obtain ⟨I, J, hI_open, hJ_open, hp₀I, hp₀J, hIJ_sub⟩ :=
    isOpen_prod_iff.mp (isOpen_interior.inter hO₀_open) p₀.1 p₀.2 ⟨hp₀W, hp₀O₀⟩
  have hf_near : ∀ p ∈ (I ×ˢ J) ∩ (G₀ ×ˢ G₀),
      |S.indicator (fun _ => (1 : ℝ)) p - σ N p₀| ≤ 1 / 4 := by
    intro p ⟨hpIJ, hpG⟩
    have hp_const : σ N p = σ N p₀ := hO₀_const p ⟨(hIJ_sub hpIJ).2, hpG⟩
    have hp_cl : p ∈ closure (AN N) := interior_subset (hIJ_sub hpIJ).1
    have hp_step : ∀ n, N ≤ n → |σ n p - σ N p| ≤ 1 / 4 := by
      intro n hn
      obtain ⟨On, hOn_open, hpOn, hOn_const⟩ := hσ_loc_const n p hpG
      obtain ⟨ON, hON_open, hpON, hON_const⟩ := hσ_loc_const N p hpG
      obtain ⟨q, hqO, hqAN⟩ := (mem_closure_iff.mp hp_cl) (On ∩ ON)
        (hOn_open.inter hON_open) ⟨hpOn, hpON⟩
      have hqn : σ n q = σ n p := hOn_const q ⟨hqO.1, hqAN.1⟩
      have hqN : σ N q = σ N p := hON_const q ⟨hqO.2, hqAN.1⟩
      rw [← hqn, ← hqN]
      exact hqAN.2 n hn
    have hlim : Tendsto (fun n => |σ n p - σ N p|) atTop
        (nhds |S.indicator (fun _ => (1 : ℝ)) p - σ N p|) :=
      ((hσ_tendsto p).sub_const (σ N p)).abs
    have hle := le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, hp_step⟩)
    rwa [hp_const] at hle
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hI_open p₀.1 hp₀I
  obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.isOpen_iff.mp hJ_open p₀.2 hp₀J
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show p₀.1 - p₀.2 - δ < p₀.1 - p₀.2 + δ by linarith)
  let J' : Set ℝ := (fun y => y + (q : ℝ)) ⁻¹' I ∩ J
  have hJ'_open : IsOpen J' := (hI_open.preimage (continuous_id.add continuous_const)).inter hJ_open
  have hp₀J' : p₀.2 ∈ J' := by
    refine ⟨hball₁ ?_, hp₀J⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : δ ≤ δ₁ := min_le_left δ₁ δ₂
    constructor <;> linarith
  obtain ⟨y₁, hy₁J', hy₁G⟩ := hG₀_dense.inter_open_nonempty J' hJ'_open ⟨p₀.2, hp₀J'⟩
  let x₁ : ℝ := y₁ + (q : ℝ)
  have hx₁I : x₁ ∈ I := hy₁J'.1
  have hy₁J : y₁ ∈ J := hy₁J'.2
  have hx₁G : x₁ ∈ G₀ := hG₀_rat y₁ hy₁G q
  have h_one : S.indicator (fun _ => (1 : ℝ)) (x₁, y₁) = 1 := by
    have hmem : (x₁, y₁) ∈ S := ⟨q, by simp [x₁]⟩
    simp [hmem]
  have hM_plus_dense : Dense (M ∪ ⋃ r : ℚ, ({y₁ + (r : ℝ)} : Set ℝ))ᶜ :=
    dense_compl_of_meager (meager_union hM (meager_rat_singleton_Union y₁))
  obtain ⟨x₂, hx₂I, hx₂_not⟩ :=
    hM_plus_dense.inter_open_nonempty I hI_open ⟨p₀.1, hp₀I⟩
  have hx₂G : x₂ ∈ G₀ := fun hxM => hx₂_not (Or.inl hxM)
  have h_zero : S.indicator (fun _ => (1 : ℝ)) (x₂, y₁) = 0 := by
    have hnmem : (x₂, y₁) ∉ S := by
      rintro ⟨r, hr⟩
      apply hx₂_not
      refine Or.inr (Set.mem_iUnion.mpr ⟨r, ?_⟩)
      simp only [Set.mem_singleton_iff]
      linarith
    simp [hnmem]
  have hb₁ := hf_near (x₁, y₁) ⟨⟨hx₁I, hy₁J⟩, ⟨hx₁G, hy₁G⟩⟩
  have hb₂ := hf_near (x₂, y₁) ⟨⟨hx₂I, hy₁J⟩, ⟨hx₂G, hy₁G⟩⟩
  rw [h_one] at hb₁
  rw [h_zero] at hb₂
  have hbound : (1 : ℝ) ≤ |1 - σ N p₀| + |0 - σ N p₀| := by
    calc
      (1 : ℝ) = |(1 - σ N p₀) - (0 - σ N p₀)| := by norm_num
      _ ≤ |1 - σ N p₀| + |0 - σ N p₀| := abs_sub _ _
  linarith
