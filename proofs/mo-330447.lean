import OMAStatements.S_mo_330447
import Mathlib
-- Credit: @pankajarm

namespace OMA.Sol_mo_330447

open OMA.S_mo_330447
open scoped DirectSum

section
variable {R : Type} [Ring R]

lemma part1 (τ : Assignment R) (hτ : Good τ) :
    ClosedClass (Fixed τ) ∧ Trace (Fixed τ) = τ := by
  obtain ⟨h1, h2, h3⟩ := hτ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro M N f hf hM
    unfold Fixed at hM ⊢
    rw [eq_top_iff, ← LinearMap.range_eq_top.2 hf, LinearMap.range_eq_map, ← hM]
    exact h1 f
  · intro ι V hV
    classical
    unfold Fixed
    rw [eq_top_iff]
    rintro x -
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of i y =>
      have hy : y ∈ τ (V i) := by rw [hV i]; trivial
      have := h1 (M := V i) (N := ModuleCat.of R (⨁ i, (V i : Type)))
        (DirectSum.lof R ι (fun i => (V i : Type)) i) ⟨y, hy, rfl⟩
      rwa [DirectSum.lof_eq_of] at this
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  · intro M hM
    exact ⟨τ M, h3 M hM, h2 M⟩
  · funext M
    apply le_antisymm
    · apply iSup_le
      rintro ⟨S, hS⟩
      have := h1 (M := ModuleCat.of R S) (N := M) S.subtype
      unfold Fixed at hS
      rw [hS, ← LinearMap.range_eq_map, Submodule.range_subtype] at this
      exact this
    · exact le_iSup_of_le (ι := {S : Submodule R M // Fixed τ (ModuleCat.of R S)})
        ⟨τ M, h2 M⟩ le_rfl

lemma closed_map (P : ModuleCat R → Prop) (hP : ClosedClass P) {M N : ModuleCat R}
    (f : M →ₗ[R] N) (S : Submodule R M) (hS : P (ModuleCat.of R S)) :
    P (ModuleCat.of R (Submodule.map f S)) :=
  hP.1 (M := ModuleCat.of R S) (N := ModuleCat.of R (Submodule.map f S))
    (f.submoduleMap S) (LinearMap.submoduleMap_surjective f S) hS

lemma closed_top (P : ModuleCat R → Prop) (hP : ClosedClass P) (M : ModuleCat R)
    (hM : P M) : P (ModuleCat.of R (⊤ : Submodule R M)) :=
  hP.1 (M := M) (N := ModuleCat.of R (⊤ : Submodule R M))
    (Submodule.topEquiv.symm : (M : Type) ≃ₗ[R] (⊤ : Submodule R M)).toLinearMap
    (Submodule.topEquiv.symm : (M : Type) ≃ₗ[R] (⊤ : Submodule R M)).surjective hM

lemma le_trace (P : ModuleCat R → Prop) (M : ModuleCat R) (S : Submodule R M)
    (hS : P (ModuleCat.of R S)) : S ≤ Trace P M :=
  le_iSup_of_le (ι := {S : Submodule R M // P (ModuleCat.of R S)}) ⟨S, hS⟩ le_rfl

lemma part2 (P : ModuleCat R → Prop) (hP : ClosedClass P) :
    Good (Trace P) ∧ Fixed (Trace P) = P := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro M N f
    unfold Trace
    rw [Submodule.map_iSup]
    apply iSup_le
    rintro ⟨S, hS⟩
    exact le_trace P N _ (closed_map P hP f S hS)
  · intro M
    set K := Trace P M with hK
    rw [eq_top_iff]
    rw [← Submodule.map_le_map_iff_of_injective (f := K.subtype) K.injective_subtype]
    rw [Submodule.map_top, Submodule.range_subtype]
    conv_lhs => rw [hK]
    apply iSup_le
    rintro ⟨S, hS⟩
    have hSK : S ≤ K := le_trace P M S hS
    have hP' := closed_map P hP (M := ModuleCat.of R S) (N := ModuleCat.of R K)
      (Submodule.inclusion hSK) ⊤ (closed_top P hP (ModuleCat.of R S) hS)
    have hle := le_trace P (ModuleCat.of R K) _ hP'
    intro x hx
    refine ⟨⟨x, hSK hx⟩, hle ⟨⟨x, hx⟩, trivial, rfl⟩, rfl⟩
  · intro M hM
    obtain ⟨S, hS0, hS⟩ := hP.2.2 M hM
    intro hbot
    apply hS0
    rw [eq_bot_iff, ← hbot]
    exact le_trace P M S hS
  · funext M
    apply propext
    constructor
    · intro hT
      unfold Fixed at hT
      classical
      let ι := {S : Submodule R M // P (ModuleCat.of R S)}
      let V : ι → ModuleCat R := fun S => ModuleCat.of R S.val
      have hD := hP.2.1 V (fun S => S.property)
      let g : (⨁ i, (V i : Type)) →ₗ[R] M :=
        DirectSum.toModule R ι M (fun S => S.val.subtype)
      apply hP.1 (M := ModuleCat.of R (⨁ i, (V i : Type))) (N := M) g _ hD
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hT]
      apply iSup_le
      rintro ⟨S, hS⟩ x hx
      refine ⟨DirectSum.lof R ι (fun i => (V i : Type)) ⟨S, hS⟩ ⟨x, hx⟩, ?_⟩
      simp only [g, DirectSum.toModule_lof]
      rfl
    · intro hM
      unfold Fixed
      rw [eq_top_iff]
      exact le_trace P M ⊤ (closed_top P hP M hM)

end

theorem sol : type_of% @OMA.S_mo_330447.main :=
  fun _ _ => ⟨fun τ hτ => part1 τ hτ, fun P hP => part2 P hP⟩

end OMA.Sol_mo_330447

theorem OMA.solution : type_of% @OMA.S_mo_330447.main := OMA.Sol_mo_330447.sol
