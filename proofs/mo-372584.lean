import OMAStatements.S_mo_372584
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.CompactlyGenerated.Basic

open OMA.S_mo_372584
open scoped BigOperators

namespace OMA.P_mo_372584

variable {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
  [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]

lemma cyclic (h : LieSubalgebra K l) (I : LieIdeal K l)
    (hs : h.toSubmodule ⊔ I.toSubmodule = ⊤) (μ : h → K) (v : M)
    (hv : v ∈ weightSpace h M μ) :
    ∃ N : LieSubmodule K l M, v ∈ N ∧
      N.toSubmodule = (LieSubmodule.lieSpan K I.toLieSubalgebra {v}).toSubmodule := by
  let P := LieSubmodule.lieSpan K I.toLieSubalgebra ({v} : Set M)
  have hp (x : h) : ∀ w ∈ P, ⁅(x : l), w⁆ ∈ P := by
    intro w hw
    induction hw using LieSubmodule.lieSpan_induction with
    | mem w hw =>
      have hw' : w = v := hw
      subst w
      change ∀ x : h, ⁅(x : l), v⁆ = μ x • v at hv
      rw [hv x]
      exact P.smul_mem _ (LieSubmodule.subset_lieSpan (Set.mem_singleton v))
    | zero => simp
    | add a b ha hb ia ib => rw [lie_add]; exact P.add_mem ia ib
    | smul c a ha ia => rw [lie_smul]; exact P.smul_mem _ ia
    | lie y a ha ia =>
      change ⁅(x : l), ⁅(y : l), a⁆⁆ ∈ P
      rw [leibniz_lie]
      exact P.add_mem (P.lie_mem (x := ⟨⁅(x : l), (y : l)⁆, I.lie_mem (x := (x : l)) y.property⟩) ha)
        (P.lie_mem (x := y) ia)
  let N : LieSubmodule K l M :=
    { P.toSubmodule with
      lie_mem := by
        intro x w hw
        have hx : x ∈ h.toSubmodule ⊔ I.toSubmodule := by rw [hs]; trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        rw [add_lie]
        exact P.add_mem (hp ⟨a, ha⟩ w hw) (P.lie_mem (x := ⟨b, hb⟩) hw) }
  exact ⟨N, LieSubmodule.subset_lieSpan (Set.mem_singleton v), rfl⟩

lemma independent (h : LieSubalgebra K l) : iSupIndep (weightSpace h M) := by
  have he : weightSpace h M = fun μ => ⨅ x : h,
      Module.End.eigenspace (LieModule.toEnd K l M (x : l)) (μ x) := by
    funext μ
    ext w
    simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    rfl
  rw [he]
  exact iSupIndep.iInf _ fun x => Module.End.eigenspaces_iSupIndep _

lemma components (h : LieSubalgebra K l) (N : Submodule K M)
    (hn : ∀ x : h, ∀ w ∈ N, ⁅(x : l), w⁆ ∈ N)
    (s : Finset (h → K)) (f : (h → K) → M)
    (hf : ∀ μ, f μ ∈ weightSpace h M μ)
    (hs : ∑ μ ∈ s, f μ ∈ N) : ∀ μ ∈ s, f μ ∈ N := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert ν s hν ih =>
    rw [Finset.sum_insert hν] at hs
    have hrest : ∀ μ ∈ s, f μ ∈ N := by
      intro μ hμ
      have hne : μ ≠ ν := fun e => hν (e ▸ hμ)
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
      let A : M →ₗ[K] M := LieModule.toEnd K l M (x : l) - ν x • LinearMap.id
      have hA (w) (hw : w ∈ N) : A w ∈ N := N.sub_mem (hn x w hw) (N.smul_mem _ hw)
      have hAf (ρ) : A (f ρ) = (ρ x - ν x) • f ρ := by
        change ⁅(x : l), f ρ⁆ - ν x • f ρ = _
        rw [show ⁅(x : l), f ρ⁆ = ρ x • f ρ from hf ρ x, sub_smul]
      have hsum : ∑ ρ ∈ s, A (f ρ) ∈ N := by
        have hh := hA _ hs
        rw [map_add, map_sum, hAf ν, sub_self, zero_smul, zero_add] at hh
        exact hh
      have hm := ih (fun ρ => A (f ρ)) (fun ρ => by rw [hAf]; exact (weightSpace h M ρ).smul_mem _ (hf ρ)) hsum μ hμ
      change A (f μ) ∈ N at hm
      rw [hAf] at hm
      have := N.smul_mem (μ x - ν x)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hx), one_smul] at this
    have hv := N.sub_mem hs (N.sum_mem hrest)
    rw [add_sub_cancel_right] at hv
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμ
    · exact hv
    · exact hrest μ hμ

lemma decomposition (h : LieSubalgebra K l) (hs : (⨆ μ : h → K, weightSpace h M μ) = ⊤)
    (N : Submodule K M) (hn : ∀ x : h, ∀ w ∈ N, ⁅(x : l), w⁆ ∈ N) :
    N = ⨆ μ : h → K, N ⊓ weightSpace h M μ := by
  classical
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  intro u hu
  have hu' : u ∈ ⨆ μ : h → K, weightSpace h M μ := by rw [hs]; trivial
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hu'
  exact Submodule.sum_mem _ fun μ hm => le_iSup (fun ρ => N ⊓ weightSpace h M ρ) μ
    ⟨components h N hn f.support f hf hu μ hm, hf μ⟩

lemma finiteBelow {A B : LieSubmodule K l M} (h : A ≤ B) [Module.Finite K B] :
    Module.Finite K A := Module.Finite.of_injective (LieSubmodule.inclusion h).toLinearMap
      (fun _ _ e => Subtype.ext (congrArg (fun z : B => (z : M)) e))

lemma finiteAtom (W : LieSubmodule K l M) [Module.Finite K W] (hw : W ≠ ⊥) :
    ∃ A ≤ W, IsAtom A := by
  obtain ⟨A, hA⟩ := exists_minimalFor_of_wellFoundedLT
    (fun A : LieSubmodule K l M => A ≤ W ∧ A ≠ ⊥)
    (fun A => Module.finrank K A) ⟨W, le_rfl, hw⟩
  refine ⟨A, hA.prop.1, hA.prop.2, fun B hb => ?_⟩
  by_contra hB
  letI : Module.Finite K A.toSubmodule := finiteBelow hA.prop.1
  have hlt' : B.toSubmodule < A.toSubmodule :=
    (LieSubmodule.toSubmodule_orderEmbedding K l M).lt_iff_lt.mpr hb
  have hlt := Submodule.finrank_lt_finrank_of_lt hlt' 
  exact (not_le_of_gt hlt) (hA.le_of_le ⟨hb.le.trans hA.prop.1, hB⟩ hlt.le)

lemma semisimple
    (hf : ∀ u : M, ∃ N : LieSubmodule K l M, Module.Finite K N ∧ u ∈ N)
    (hc : ∀ N : LieSubmodule K l M, Module.Finite K N → ∀ U : LieSubmodule K l M,
      U ≤ N → ∃ W : LieSubmodule K l M, W ≤ N ∧ U ⊓ W = ⊥ ∧ U ⊔ W = N) :
    ∃ T : Set (LieSubmodule K l M),
      (∀ S ∈ T, IsAtom S ∧ Module.Finite K S) ∧
      iSupIndep (fun S : T => (S : LieSubmodule K l M)) ∧
      (⨆ S : T, (S : LieSubmodule K l M)) = ⊤ := by
  let S : LieSubmodule K l M := sSup {A | IsAtom A}
  have htop : S = ⊤ := by
    refine top_unique (fun u _ => ?_)
    obtain ⟨N, hN, hu⟩ := hf u
    obtain ⟨W, hWN, hd, he⟩ := hc N hN (S ⊓ N) inf_le_right
    have hw : W = ⊥ := by
      by_contra hwn
      letI := hN
      letI := finiteBelow hWN
      obtain ⟨A, hAW, ha⟩ := finiteAtom W hwn
      have hAS : A ≤ S := le_sSup ha
      exact ha.1 (le_bot_iff.mp (hd ▸ le_inf (le_inf hAS (hAW.trans hWN)) hAW))
    rw [hw, sup_bot_eq] at he
    have hu' : u ∈ S ⊓ N := by rw [he]; exact hu
    exact (inf_le_left : S ⊓ N ≤ S) hu' 
  obtain ⟨T, hi, ht, ha⟩ := exists_sSupIndep_of_sSup_atoms_eq_top htop
  refine ⟨T, fun A hA => ⟨ha hA, ?_⟩, (sSupIndep_iff T).mp hi, ?_⟩
  · have hne := (ha hA).1
    obtain ⟨u, hu, h0⟩ : ∃ u ∈ A, u ≠ (0 : M) := by
      by_contra hh
      push_neg at hh
      exact hne ((LieSubmodule.eq_bot_iff A).mpr hh)
    obtain ⟨N, hN, hn⟩ := hf u
    have hab : A ⊓ N ≠ ⊥ := by
      intro e
      have hmem : u ∈ A ⊓ N := (LieSubmodule.mem_inf A N u).mpr ⟨hu, hn⟩
      rw [e, LieSubmodule.mem_bot] at hmem
      exact h0 hmem
    have hle : A ≤ N := by
      by_contra hh
      exact hab ((ha hA).2 _ (lt_of_le_of_ne inf_le_left (fun e => hh (e ▸ inf_le_right))))
    letI := hN
    exact finiteBelow hle
  · rwa [← sSup_eq_iSup']

end OMA.P_mo_372584

open OMA.P_mo_372584

theorem OMA.solution : type_of% @OMA.S_mo_372584.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K l M _ _ _ _ _ _ _ h I hs
    refine ⟨cyclic h I hs, fun ht => ⟨independent h, decomposition h ht⟩, ?_⟩
    intro ht hf u
    have hmem : u ∈ ⨆ μ : h → K, weightSpace h M μ := by rw [ht]; trivial
    obtain ⟨f, hf', rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem
    change ∃ N : LieSubmodule K l M, Module.Finite K N ∧ (∑ i ∈ f.support, f i) ∈ N
    induction f.support using Finset.induction_on with
    | empty => exact ⟨⊥, inferInstance, by simp⟩
    | insert μ s hμ ih =>
      obtain ⟨N, hN, hn⟩ := ih
      obtain ⟨P, hp, he⟩ := cyclic h I hs μ (f μ) (hf' μ)
      have hP : Module.Finite K P := by
        change Module.Finite K P.toSubmodule
        rw [he]
        exact hf μ (f μ) (hf' μ)
      letI := hN
      letI := hP
      refine ⟨P ⊔ N, ?_, ?_⟩
      · change Module.Finite K (P ⊔ N).toSubmodule
        rw [LieSubmodule.sup_toSubmodule]
        infer_instance
      · rw [Finset.sum_insert hμ]
        exact (P ⊔ N).add_mem (LieSubmodule.mem_sup_left hp) (LieSubmodule.mem_sup_right hn)
  · exact semisimple
  · let D (X : leviSL3) : sl3Q := ⟨Matrix.diagonal fun i => X.1.1 i i, by
      change Matrix.trace (Matrix.diagonal fun i => X.1.1 i i) = 0
      rw [Matrix.trace_diagonal]
      exact X.1.2⟩
    let E (X : leviSL3) : leviSL3 := ⟨D X, by
      change (D X).1 0 2 = 0 ∧ (D X).1 1 2 = 0 ∧ (D X).1 2 0 = 0 ∧ (D X).1 2 1 = 0
      simp [D, Matrix.diagonal_apply]⟩
    refine ⟨top_unique ?_, ?_, ?_⟩
    · intro X _
      apply Submodule.mem_sup.mpr
      refine ⟨E X, ?_, X - E X, ?_, by abel⟩
      · change (D X).1 0 1 = 0 ∧ (D X).1 1 0 = 0
        simp [D, Matrix.diagonal_apply]
      · change X.1.1 2 2 - (D X).1 2 2 = 0
        simp [D]
    · intro he
      let X : leviSL3 := ⟨⟨Matrix.diagonal (fun i : Fin 3 => if i = 0 then (1 : ℚ) else if i = 2 then -1 else 0), by
        change Matrix.trace (Matrix.diagonal (fun i : Fin 3 => if i = 0 then (1 : ℚ) else if i = 2 then -1 else 0)) = 0
        decide +kernel⟩, by
        change Matrix.diagonal (fun i : Fin 3 => if i = 0 then (1 : ℚ) else if i = 2 then -1 else 0) 0 2 = 0 ∧ _
        decide⟩
      have hx : X ∈ sl2IdealLevi := he ▸ trivial
      change X.1.1 2 2 = 0 at hx
      exact (show X.1.1 2 2 ≠ 0 by decide +kernel) hx
    · intro he
      let X : leviSL3 := ⟨LieAlgebra.SpecialLinear.single (0 : Fin 3) 1 (by decide) 1, by
        change Matrix.single (0 : Fin 3) 1 (1 : ℚ) 0 2 = 0 ∧ _
        decide⟩
      have hx : X ∈ cartanLevi := he ▸ trivial
      change X.1.1 0 1 = 0 ∧ _ at hx
      norm_num [X, LieAlgebra.SpecialLinear.val_single, Matrix.single_apply] at hx
