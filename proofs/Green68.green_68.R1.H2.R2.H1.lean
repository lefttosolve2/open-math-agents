import OMAReductions.R_Green68_green_68_R1_H2_R2
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
namespace CubicArcs

private theorem sum_exponents (n : Fin 2 →₀ ℕ) :
    n.sum (fun _ e ↦ e) = n 0 + n 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

private noncomputable def cubicExponents :
    {n : Fin 2 →₀ ℕ // n.sum (fun _ e ↦ e) ≤ 3} ≃
      {p : Fin 4 × Fin 4 // p.1.val + p.2.val ≤ 3} where
  toFun n := by
    have h : n.val 0 + n.val 1 ≤ 3 := (sum_exponents n.val) ▸ n.property
    exact ⟨(⟨n.val 0, by omega⟩, ⟨n.val 1, by omega⟩), h⟩
  invFun p := by
    refine ⟨Finsupp.equivFunOnFinite.symm ![p.val.1.val, p.val.2.val], ?_⟩
    rw [sum_exponents]
    simpa using p.property
  left_inv n := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp

theorem dim_cubic (K : Type*) [Field K] :
    Module.finrank K (MvPolynomial.restrictTotalDegree (Fin 2) K 3) = 10 := by
  unfold MvPolynomial.restrictTotalDegree
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)]
  change Nat.card {n : Fin 2 →₀ ℕ // n.sum (fun _ e ↦ e) ≤ 3} = 10
  rw [Nat.card_congr cubicExponents, Nat.card_eq_fintype_card]
  decide

end CubicArcs
namespace CubicArcs

/-- A finite set on which no nonzero polynomial of total degree at most three vanishes
contains ten points with the same property. -/
theorem small_witness {K : Type*} [Field K] (A : Finset (Fin 2 → K))
    (hdim : Module.finrank K (MvPolynomial.restrictTotalDegree (Fin 2) K 3) = 10)
    (hA : ¬ ∃ F : MvPolynomial (Fin 2) K,
      F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ A, MvPolynomial.eval x F = 0) :
    ∃ B : Finset (Fin 2 → K), B ⊆ A ∧ B.card = 10 ∧
      ¬ ∃ F : MvPolynomial (Fin 2) K,
        F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ B, MvPolynomial.eval x F = 0 := by
  classical
  let V := MvPolynomial.restrictTotalDegree (Fin 2) K 3
  let evalAt (x : Fin 2 → K) : Module.Dual K V :=
    (MvPolynomial.aeval x).toLinearMap.comp V.subtype
  let S : Set (Module.Dual K V) := evalAt '' (A : Set (Fin 2 → K))
  have hAker : (Submodule.span K S).dualCoannihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro P hP
    have hvan := (Submodule.mem_dualCoannihilator P).mp hP
    by_contra hPne
    exact hA ⟨P.1, fun h => hPne (Subtype.ext h),
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 P.1).mp P.2,
      fun x hx => hvan (evalAt x) (Submodule.subset_span ⟨x, hx, rfl⟩)⟩
  have hsize : Module.finrank K (Submodule.span K S) = 10 := by
    calc
      Module.finrank K (Submodule.span K S) = Module.finrank K V := by
        have hadd : Module.finrank K (Submodule.span K S) +
            Module.finrank K (Submodule.span K S).dualCoannihilator = Module.finrank K V :=
          Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span K S)
        rwa [hAker, finrank_bot, add_zero] at hadd
      _ = 10 := hdim
  obtain ⟨f, hfmem, hfspan, hfind⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  change ∀ i, ∃ x, x ∈ A ∧ evalAt x = f i at hfmem
  choose point hpoint_mem hpoint_eval using hfmem
  have hpoint_inj : Function.Injective point := by
    intro i j hij
    exact hfind.injective ((hpoint_eval i).symm.trans ((congrArg evalAt hij).trans (hpoint_eval j)))
  let B := Finset.univ.image point
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hpoint_mem i
  · change (Finset.univ.image point).card = 10
    rw [Finset.card_image_of_injective _ hpoint_inj, Finset.card_univ, Fintype.card_fin, hsize]
  · rintro ⟨F, hF, hdeg, hvan⟩
    let P : V := ⟨F, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 F).mpr hdeg⟩
    have hP : P ∈ (Submodule.span K S).dualCoannihilator := by
      rw [← hfspan]
      change P ∈ ((Submodule.span K (Set.range f)).dualCoannihilator : Set V)
      rw [Submodule.coe_dualCoannihilator_span]
      rintro _ ⟨i, rfl⟩
      rw [← hpoint_eval i]
      exact hvan (point i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    exact hF (congrArg (fun Q : V => Q.1) ((Submodule.eq_bot_iff _).mp hAker P hP))

end CubicArcs
namespace CubicArcs
open Green68 MvPolynomial
variable {p : ℕ} [Fact p.Prime]

def onCurve (A : Finset (Fin 2 → ZMod p)) : Prop := ∃ F : (MvPolynomial (Fin 2) (ZMod p)), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ A, eval x F = 0

theorem packing (small : ∀ A : Finset (Fin 2 → ZMod p), ¬onCurve A → ∃ B ⊆ A, B.card = 10 ∧ ¬onCurve B)
    (A : Finset (Fin 2 → ZMod p)) : ∃ M : Finset (Finset (Fin 2 → ZMod p)),
      (∀ B ∈ M, B ⊆ A ∧ B.card = 10 ∧ ¬onCurve B) ∧ (M : Set (Finset (Fin 2 → ZMod p))).PairwiseDisjoint id ∧
      ∃ F : (MvPolynomial (Fin 2) (ZMod p)), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ numOffCurve F A ≤ 10*M.card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : onCurve A
    · obtain ⟨F,hF,hd,hz⟩ := h
      exact ⟨∅,by simp,by simp,F,hF,hd,by simp [(numOffCurve_eq_zero_iff F A).2 hz]⟩
    obtain ⟨B,hBA,hB,hbad⟩ := small A h
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : A \ B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun he => by
      obtain ⟨x,hx⟩ := hne
      have : x ∈ A \ B := he.symm ▸ hBA hx
      exact (Finset.mem_sdiff.mp this).2 hx⟩
    obtain ⟨M,hM,hdis,F,hF,hd,hmiss⟩ := ih _ hlt
    have hsep {C : Finset (Fin 2 → ZMod p)} (hc : C ∈ M) : Disjoint B C := by
      exact Finset.disjoint_left.mpr fun x hx hxc => (Finset.mem_sdiff.mp ((hM C hc).1 hxc)).2 hx
    have hnot : B ∉ M := fun hb => (Finset.disjoint_left.mp (hsep hb) hne.choose_spec hne.choose_spec)
    refine ⟨insert B M,?_,?_,F,hF,hd,?_⟩
    · intro C hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ⟨hBA,hB,hbad⟩
      · exact ⟨(hM C hc).1.trans Finset.sdiff_subset,(hM C hc).2⟩
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hdis,fun C hc _ => hsep hc⟩
    · have hs : A.filter (fun x => eval x F ≠ 0) ⊆ ((A \ B).filter (fun x => eval x F ≠ 0)) ∪ B := by
        intro x hx
        obtain ⟨ha,hx⟩ := Finset.mem_filter.mp hx
        by_cases hb : x ∈ B
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hb⟩,hx⟩)
      have hf := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
      change numOffCurve F A ≤ numOffCurve F (A \ B) + B.card at hf
      rw [Finset.card_insert_of_notMem hnot]
      omega

end CubicArcs
theorem OMA.solution : OMA.R_Green68_green_68_R1_H2_R2.H1 := by
  intro p _ A
  exact CubicArcs.packing (fun B h => CubicArcs.small_witness B (CubicArcs.dim_cubic _) h) A
