import OMAStatements.S_mo_223869

open OMA.S_mo_223869 Set

theorem OMA.solution : type_of% @OMA.S_mo_223869.main := by
  classical
  have cmix {m : ℕ} (a : Fin m → ℝ) : Continuous (fun b : Weights m => |mix b a|) :=
    (continuous_finset_sum _ fun j _ => ((continuous_apply j).comp continuous_subtype_val).mul continuous_const).abs
  have signed {I : Type} {m : ℕ} (A : I → Fin m → ℝ) (t : ℝ) :
      signLP A t ↔ ∃ c : Weights m, ∀ i, t ≤ |mix c (A i)| := by
    constructor
    · rintro ⟨s,c,h⟩
      refine ⟨c, fun i => (h i).trans ?_⟩
      split <;> first | exact le_abs_self _ | exact neg_le_abs _
    · rintro ⟨c,h⟩
      refine ⟨fun i => decide (0 ≤ mix c (A i)), c, fun i => ?_⟩
      by_cases hi : 0 ≤ mix c (A i)
      · simpa [hi, abs_of_nonneg hi] using h i
      · simpa [hi, abs_of_neg (lt_of_not_ge hi)] using h i
  have optimize {I : Type} [Nonempty I] {m : ℕ} [NeZero m] (A : I → Fin m → ℝ) :
      ∃ c : Weights m, ∀ t : ℝ, (∀ i, t ≤ |mix c (A i)|) ↔
         ∃ b : Weights m, ∀ i, t ≤ |mix b (A i)| := by
    let K : Set (Weights m × ℝ) := ⋂ i, {p | p.2 ≤ |mix p.1 (A i)|}
    have hK : IsClosed K := by
      apply isClosed_iInter
      intro i
      apply isClosed_le continuous_snd
      exact (cmix (A i)).comp continuous_fst
    have hclosed := isClosedMap_snd_of_compactSpace K hK
    have hmem (t : ℝ) : t ∈ Prod.snd '' K ↔ ∃ b : Weights m, ∀ i, t ≤ |mix b (A i)| := by
      simp [K, Set.mem_image, Prod.exists]
    have b₀ : Weights m := ⟨_,single_mem_stdSimplex ℝ (0 : Fin m)⟩
    letI : Nonempty (Weights m) := ⟨b₀⟩
    have hnonempty : (Prod.snd '' K).Nonempty :=
      ⟨0,(hmem 0).mpr ⟨b₀,fun i => abs_nonneg _⟩⟩
    let k : I := Classical.arbitrary I
    have hc : Continuous (fun b : Weights m => |mix b (A k)|) := cmix _
    obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
    have hbounded : BddAbove (Prod.snd '' K) := by
      refine ⟨|mix z (A k)|, fun t ht => ?_⟩
      obtain ⟨b,hb⟩ := (hmem t).mp ht
      exact (hb k).trans (hz (Set.mem_univ b))
    have hm := hclosed.isGreatest_csSup hnonempty hbounded
    obtain ⟨c,hc⟩ := (hmem _).mp hm.1
    exact ⟨c, fun t => ⟨fun h => ⟨c,h⟩,fun h i => (hm.2 ((hmem t).mpr h)).trans (hc i)⟩⟩
  constructor
  · intro n m _ _ A
    obtain ⟨c,hc⟩ := optimize A
    obtain ⟨i, _, hi⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Fin n))).exists_isMinOn
      Set.univ_nonempty (f := fun k => |mix c (A k)|) (continuous_of_discreteTopology.continuousOn)
    have small (k) : |mix c (A i)| ≤ |mix c (A k)| := hi (Set.mem_univ k)
    have val (t : ℝ) : t ≤ |mix c (A i)| ↔ ∀ k, t ≤ |mix c (A k)| :=
      ⟨fun h k => h.trans (small k), fun h => h i⟩
    exact ⟨c,i,fun t => ⟨(val t).trans ((hc t).trans (signed A t).symm),val t⟩⟩
  · intro d m _ X hX hne f hf
    letI : Nonempty X := hne.to_subtype
    let A (x : X) (j : Fin m) := f j x
    obtain ⟨c,hc⟩ := optimize A
    have hcont : ContinuousOn (fun x => |mix c (fun j => f j x)|) X := by
      apply ContinuousOn.abs
      exact continuousOn_finset_sum _ fun j _ => continuousOn_const.mul (hf j).continuousOn
    obtain ⟨x₀,h₀,hmin⟩ := hX.exists_isMinOn hne hcont
    let y : X := ⟨x₀,h₀⟩
    have val (t : ℝ) : t ≤ |mix c (A y)| ↔ ∀ x, t ≤ |mix c (A x)| :=
      ⟨fun h x => h.trans (hmin x.property), fun h => h y⟩
    refine ⟨c,y,fun t => ⟨(val t).trans ((hc t).trans ?_),val t⟩⟩
    constructor
    · rintro ⟨b,hb⟩ F
      exact (signed _ t).mpr ⟨b,fun k => hb k.val⟩
    · intro h
      let D (x : X) : Set (Weights m) := {b | t ≤ |mix b (A x)|}
      have hD (x) : IsClosed (D x) := by
        apply isClosed_le continuous_const
        exact cmix _
      have hall := isCompact_univ.inter_iInter_nonempty D hD (fun F => by
        obtain ⟨b,hb⟩ := (signed _ t).mp (h F)
        exact ⟨b,Set.mem_univ _,Set.mem_iInter₂.mpr fun x hx => hb ⟨x,hx⟩⟩)
      obtain ⟨b,_,hb⟩ := hall
      exact ⟨b, Set.mem_iInter.mp hb⟩
