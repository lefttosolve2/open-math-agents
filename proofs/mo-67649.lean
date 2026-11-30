import OMAStatements.S_mo_67649
import Mathlib

/-! The statement is false. Take a rational-linear complement `H` of the rationals inside the reals.
It is a Vitali set for the subgroup of rationals. If `H ∪ (H + 1)` were a Vitali set for a subgroup
`G`, the point `1 / 2` would be `w + g` with `w` in the union and `g` in `G`; doubling gives an element
`h + 1` of `H + 1` (with `h` in `H`) lying in `G`, so `h + 1` and `0` are two distinct points of the
union that differ by an element of `G`. -/

namespace OMA.Aux_mo67649

open OMA.S_mo_67649

/-- The rationals as an additive subgroup of the reals. -/
def ratGroup : AddSubgroup ℝ where
  carrier := Set.range ((↑) : ℚ → ℝ)
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, Rat.cast_add a b⟩
  zero_mem' := ⟨0, Rat.cast_zero⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, Rat.cast_neg a⟩

lemma ratGroup_coe : ((ratGroup : AddSubgroup ℝ) : Set ℝ) = Set.range ((↑) : ℚ → ℝ) := rfl

lemma mem_ratGroup_iff {x : ℝ} : x ∈ ratGroup ↔ ∃ q : ℚ, (q : ℝ) = x := Iff.rfl

lemma mem_ratGroup_of_mem_span {x : ℝ} (hx : x ∈ Submodule.span ℚ {(1 : ℝ)}) : x ∈ ratGroup := by
  rcases Submodule.mem_span_singleton.mp hx with ⟨q, rfl⟩
  exact mem_ratGroup_iff.mpr ⟨q, by simp [Rat.smul_def]⟩

lemma mem_span_of_mem_ratGroup {x : ℝ} (hx : x ∈ ratGroup) : x ∈ Submodule.span ℚ {(1 : ℝ)} := by
  rcases mem_ratGroup_iff.mp hx with ⟨q, rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨q, by simp [Rat.smul_def]⟩

lemma isVitali_of_isCompl (H : Submodule ℚ ℝ) (hH : IsCompl H (Submodule.span ℚ {(1 : ℝ)})) :
    IsVitali (H : Set ℝ) := by
  unfold IsVitali
  refine ⟨ratGroup, ?_, ?_, ?_⟩
  · rw [ratGroup_coe]
    exact Set.countable_range _
  · rw [ratGroup_coe]
    exact Rat.denseRange_cast
  · intro x
    have hx : x ∈ H ⊔ Submodule.span ℚ {(1 : ℝ)} := by
      rw [hH.sup_eq_top]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨h, hh, z, hz, rfl⟩
    refine ⟨h, ⟨hh, ?_⟩, ?_⟩
    · have e : h + z - h = z := by ring
      rw [e]
      exact mem_ratGroup_of_mem_span hz
    · rintro v ⟨hv, hvz⟩
      have h1 : h - v ∈ H := H.sub_mem hh hv
      have h2 : h - v ∈ Submodule.span ℚ {(1 : ℝ)} := by
        have e : h - v = (h + z - v) - z := by ring
        rw [e]
        exact Submodule.sub_mem _ (mem_span_of_mem_ratGroup hvz) hz
      have h3 : h - v ∈ H ⊓ Submodule.span ℚ {(1 : ℝ)} := ⟨h1, h2⟩
      rw [hH.inf_eq_bot] at h3
      have h4 : h - v = 0 := (Submodule.mem_bot ℚ).mp h3
      linarith

end OMA.Aux_mo67649

open OMA.S_mo_67649 OMA.Aux_mo67649 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67649.main) := by
  intro hmain
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl (Submodule.span ℚ {(1 : ℝ)})
  have hV : IsVitali (H : Set ℝ) := isVitali_of_isCompl H hH.symm
  have hW := hmain (H : Set ℝ) 1 hV
  unfold IsVitali at hW
  obtain ⟨G, -, -, hG⟩ := hW
  have one_not : (1 : ℝ) ∉ H := by
    intro h1
    have h3 : (1 : ℝ) ∈ H ⊓ Submodule.span ℚ {(1 : ℝ)} := ⟨h1, Submodule.mem_span_singleton_self 1⟩
    rw [hH.symm.inf_eq_bot] at h3
    exact one_ne_zero ((Submodule.mem_bot ℚ).mp h3)
  have zeroW : (0 : ℝ) ∈ (H : Set ℝ) ∪ (fun x : ℝ => x + 1) '' (H : Set ℝ) := Or.inl H.zero_mem
  have key : ∀ h : ℝ, h ∈ H → h + 1 - 0 ∈ G → False := by
    intro h hh hmem
    have w1 : h + 1 ∈ (H : Set ℝ) ∪ (fun x : ℝ => x + 1) '' (H : Set ℝ) := Or.inr ⟨h, hh, rfl⟩
    obtain ⟨v, -, huniq⟩ := hG (h + 1)
    have e1 : h + 1 = v := huniq (h + 1) ⟨w1, by simp⟩
    have e2 : (0 : ℝ) = v := huniq 0 ⟨zeroW, hmem⟩
    have e3 : h + 1 = 0 := e1.trans e2.symm
    apply one_not
    have e4 : (1 : ℝ) = -h := by linarith
    rw [e4]
    exact H.neg_mem hh
  obtain ⟨w, ⟨hw, hwG⟩, -⟩ := hG (1 / 2)
  rcases hw with hw | ⟨h, hh, rfl⟩
  · have h2 : (1 / 2 - w) + (1 / 2 - w) ∈ G := G.add_mem hwG hwG
    apply key (-(w + w)) (H.neg_mem (H.add_mem hw hw))
    convert h2 using 1
    ring
  · have h2 : -((1 / 2 - (h + 1)) + (1 / 2 - (h + 1))) ∈ G := G.neg_mem (G.add_mem hwG hwG)
    apply key (h + h) (H.add_mem hh hh)
    convert h2 using 1
    ring
