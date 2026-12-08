import OMAStatements.S_mo_439971

namespace OMA.S_mo_439971

lemma omaTailMem {F : Filter ℕ} (hF : F ≤ Filter.cofinite) (s : Finset ℕ) :
    stemTail s ∈ F := by
  apply hF
  apply Filter.mem_cofinite.mpr
  refine (Set.finite_Iic (s.sup id)).subset ?_
  intro n hn
  change (¬ ∀ k ∈ s, k < n) at hn
  change n ≤ s.sup id
  by_contra hn'
  exact hn fun k hk => lt_of_le_of_lt (Finset.le_sup (f := id) hk) (lt_of_not_ge hn')

def omaExtend {F : Filter ℕ} (hF : F ≤ Filter.cofinite) (p : MathiasCondition F)
    (u : Finset ℕ) : MathiasCondition F :=
  ⟨(p.val.1 ∪ u, p.val.2 ∩ stemTail (p.val.1 ∪ u)),
    Filter.inter_mem p.property.1 (omaTailMem hF _), Set.inter_subset_right⟩

lemma omaExtend_le {F : Filter ℕ} (hF : F ≤ Filter.cofinite) (p : MathiasCondition F)
    (u : Finset ℕ) (hu : (u : Set ℕ) ⊆ p.val.2) : MathiasLE (omaExtend hF p u) p := by
  refine ⟨Finset.subset_union_left, Set.inter_subset_left, ?_⟩
  intro n hn
  change n ∈ (p.val.1 ∪ u) \ p.val.1 at hn
  obtain ⟨h, hnot⟩ := Finset.mem_sdiff.mp hn
  exact hu ((Finset.mem_union.mp h).resolve_left hnot)

def omaFamilyDense (F : Filter ℕ) (U : Set (Finset ℕ)) : Set (MathiasCondition F) :=
  {d | ∃ u ∈ U, u ⊆ d.val.1}

lemma omaFamilyDense_spec {F : Filter ℕ} (hF : F ≤ Filter.cofinite)
    {U : Set (Finset ℕ)} (hU : PositiveFamily F U) : MathiasDense (omaFamilyDense F U) := by
  intro p
  obtain ⟨u, hu, hsub⟩ := hU p.val.2 p.property.1
  exact ⟨omaExtend hF p u, ⟨u, hu, Finset.subset_union_right⟩, omaExtend_le hF p u hsub⟩

lemma omaSameFilter (F G : Filter ℕ) (hF : F ≤ Filter.cofinite) (hFG : F.sets ⊆ G.sets) :
    ForcesCanonicalGeneric F G ↔ F = G := by
  classical
  constructor
  · intro h
    apply le_antisymm _ (show G ≤ F from hFG)
    intro A hA
    by_contra hnot
    let U : Set (Finset ℕ) := {u | ¬ (u : Set ℕ) ⊆ A}
    have hU : PositiveFamily F U := by
      intro R hR
      have hRA : ¬ R ⊆ A := fun hr => hnot (Filter.mem_of_superset hR hr)
      obtain ⟨n, hnR, hnA⟩ : ∃ n ∈ R, n ∉ A := by
        by_contra! hh
        exact hRA hh
      refine ⟨{n}, ?_, ?_⟩
      · intro hsub
        exact hnA (hsub (by simp))
      · simpa using hnR
    let p : MathiasCondition G := ⟨(∅, A), hA, by simp [stemTail]⟩
    obtain ⟨d, hd, q, hqp, hqd⟩ := h _ (omaFamilyDense_spec hF hU) p
    obtain ⟨u, hu, hud⟩ := hd
    have hqA : (q.val.1 : Set ℕ) ⊆ A := by simpa [p] using hqp.2.2
    exact hu fun _ hn => hqA (hqd.1 (hud hn))
  · rintro rfl D hD p
    obtain ⟨d, hd, hdp⟩ := hD p
    exact ⟨d, hd, d, hdp, ⟨fun _ h => h, Set.Subset.rfl, by simp⟩⟩

section
variable {B I : Type*} [CompleteBooleanAlgebra B] {F : Filter ℕ} (X : I → ℕ → B)

lemma omaContainMono (J : Finset I) {u v : Finset ℕ} (h : u ⊆ v) :
    finiteContainmentValue X J v ≤ finiteContainmentValue X J u := by
  unfold finiteContainmentValue
  refine le_iInf fun i => le_iInf fun hi => le_iInf fun n => le_iInf fun hn => ?_
  exact iInf_le_of_le i (iInf_le_of_le hi (iInf_le_of_le n (iInf_le _ (h hn))))

lemma omaCompleteLe (hF : F ≤ Filter.cofinite) :
    completeInExtensionValue F X ≤ preservesPositiveFamiliesValue F X := by
  unfold preservesPositiveFamiliesValue
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun A => le_iInf fun hA => le_iInf fun J => ?_
  unfold completeInExtensionValue
  refine iInf_le_of_le (omaFamilyDense F U) (iInf_le_of_le (omaFamilyDense_spec hF hU)
    (iInf_le_of_le ∅ (iInf_le_of_le A (iInf_le_of_le hA (iInf_le_of_le J ?_)))))
  refine iSup_le fun d => iSup_le fun hd => ?_
  obtain ⟨u, hu, hud⟩ := hd
  unfold compatibilityValue
  apply sup_le
  · refine iSup_le fun hs => iSup_le fun _ => ?_
    have he : u = ∅ := by
      ext n
      constructor
      · exact fun hn => hs (hud hn)
      · intro hn
        simp at hn
    subst u
    refine le_iSup_of_le ∅ (le_iSup_of_le hu (le_iSup_of_le (by simp) ?_))
    simp [finiteContainmentValue]
  · refine iSup_le fun _ => iSup_le fun hsub => ?_
    have hA' : (u : Set ℕ) ⊆ A := by
      intro n hn
      exact (hsub (by simpa using hud hn)).1
    exact le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hA' (by
      simpa using omaContainMono X J hud)))

lemma omaPreservesLe (hF : F ≤ Filter.cofinite) :
    preservesPositiveFamiliesValue F X ≤ completeInExtensionValue F X := by
  unfold completeInExtensionValue
  refine le_iInf fun D => le_iInf fun hD => le_iInf fun s => le_iInf fun A => le_iInf fun hA => le_iInf fun J => ?_
  let U : Set (Finset ℕ) := {u | ∃ d ∈ D, s ⊆ d.val.1 ∧ u = d.val.1 \ s}
  have hU : PositiveFamily F U := by
    intro R hR
    let p : MathiasCondition F := ⟨(s, R ∩ stemTail s),
      Filter.inter_mem hR (omaTailMem hF s), Set.inter_subset_right⟩
    obtain ⟨d, hd, hdp⟩ := hD p
    exact ⟨d.val.1 \ s, ⟨d, hd, hdp.1, rfl⟩, hdp.2.2.trans Set.inter_subset_left⟩
  unfold preservesPositiveFamiliesValue
  refine iInf_le_of_le U (iInf_le_of_le hU (iInf_le_of_le (A ∩ stemTail s)
    (iInf_le_of_le (Filter.inter_mem hA (omaTailMem hF s)) (iInf_le_of_le J ?_))))
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun hsub => ?_
  obtain ⟨d, hd, hs, rfl⟩ := hu
  refine le_iSup_of_le d (le_iSup_of_le hd ?_)
  unfold compatibilityValue
  exact le_sup_of_le_right (le_iSup_of_le hs (le_iSup_of_le hsub le_rfl))

end
end OMA.S_mo_439971

open OMA.S_mo_439971

theorem OMA.solution : type_of% @OMA.S_mo_439971.main := by
  constructor
  · intro F G _ _ hF _ hFG
    exact omaSameFilter F G hF hFG
  · intro B _ _ I F X _ hF _ _
    exact le_antisymm (omaCompleteLe X hF) (omaPreservesLe X hF)
