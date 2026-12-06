import OMAStatements.S_mo_417449
import Mathlib

/-!
# Proof of mo-417449

Proves that when the `m`-adic completion `AdicCompletion m A` of a commutative
local ring `(A, m)` is Noetherian, `A` is Noetherian if and only if every finitely
generated ideal `J` of `A` makes `A ⧸ J` Hausdorff for the `m`-adic filtration.
The forward direction follows from Krull's intersection theorem; the converse
pulls back finite generating sets of extended ideals in `AdicCompletion m A` to a
finitely generated subideal `J ≤ I` with `I ≤ J + m ^ n` for all `n`.
-/

namespace OMA.P_mo_417449

open OMA.S_mo_417449

lemma hausdorff_quotient_of_noetherian (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (J : Ideal A) :
    IsHausdorff (IsLocalRing.maximalIdeal A) (A ⧸ J) := by
  rw [isHausdorff_iff]
  intro x hx
  have hle : IsLocalRing.maximalIdeal A ≤ Ideal.jacobson (⊥ : Ideal A) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal]
    exact bot_ne_top
  have hi := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson
    (M := A ⧸ J) (I := IsLocalRing.maximalIdeal A) hle
  have hmem : x ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal A ^ n • (⊤ : Submodule A (A ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro n
    exact SModEq.zero.mp (hx n)
  rw [hi] at hmem
  exact hmem

lemma noetherian_of_completion_noetherian_hausdorff (A : Type*) [CommRing A] [IsLocalRing A]
    (hNoeth : IsNoetherianRing (AdicCompletion (IsLocalRing.maximalIdeal A) A))
    (hHaus : ∀ J : Ideal A, J.FG → IsHausdorff (IsLocalRing.maximalIdeal A) (A ⧸ J)) :
    IsNoetherianRing A := by
  rw [isNoetherianRing_iff, isNoetherian_def]
  intro I
  let m := IsLocalRing.maximalIdeal A
  let φ : A →+* AdicCompletion m A := algebraMap A (AdicCompletion m A)
  obtain ⟨S, hS⟩ := hNoeth.noetherian (Ideal.map φ I)
  have hIspan : Ideal.map φ I = Ideal.span (φ '' (I : Set A)) := by
    rw [← Ideal.map_span, Ideal.span_eq]
  have hsub : ∀ s ∈ S, ∃ U : Finset A, (U : Set A) ⊆ (I : Set A) ∧
      s ∈ Ideal.span (φ '' (U : Set A)) := by
    classical
    intro s hs
    have hs_mem : s ∈ Ideal.span (φ '' (I : Set A)) := by
      rw [← hIspan, ← hS]
      exact Ideal.subset_span hs
    obtain ⟨V, hVI, hsV⟩ := Submodule.mem_span_finite_of_mem_span hs_mem
    have hV' : ∀ v ∈ V, ∃ a ∈ I, φ a = v := fun v hv => hVI hv
    choose g hgI hg_eq using hV'
    refine ⟨V.attach.image (fun v => g v.1 v.2), ?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_image] at ha
      rcases ha with ⟨v, _, rfl⟩
      exact hgI v.1 v.2
    · refine Ideal.span_mono ?_ hsV
      intro v hv
      refine ⟨g v hv, ?_, hg_eq v hv⟩
      simp only [Finset.mem_coe, Finset.mem_image]
      exact ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩
  classical
  choose U hUI hsU using hsub
  let T : Finset A := S.attach.biUnion (fun s => U s.1 s.2)
  have hTI : (T : Set A) ⊆ (I : Set A) := by
    intro a ha
    simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists] at ha
    rcases ha with ⟨s, hs, haU⟩
    exact hUI s hs haU
  let J : Ideal A := Ideal.span (T : Set A)
  have hJfg : J.FG := ⟨T, rfl⟩
  have hJI : J ≤ I := Ideal.span_le.mpr hTI
  have hIJ_map : Ideal.map φ I ≤ Ideal.map φ J := by
    rw [← hS, Ideal.span_le]
    intro s hs
    have hs_in : s ∈ Ideal.span (φ '' (U s hs : Set A)) := hsU s hs
    have hUT : (U s hs : Set A) ⊆ (T : Set A) := by
      intro a ha
      simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨s, hs, ha⟩
    have hspan_le : Ideal.span (φ '' (U s hs : Set A)) ≤ Ideal.map φ J := by
      dsimp [J]
      rw [Ideal.map_span]
      exact Ideal.span_mono (Set.image_mono hUT)
    exact hspan_le hs_in
  have hIJ : I ≤ J := by
    intro y hy
    have hy_map : φ y ∈ Ideal.map φ J := hIJ_map (Ideal.mem_map_of_mem φ hy)
    have hquot_mem : ∀ n : ℕ, (Ideal.Quotient.mk J y : A ⧸ J) ∈
        (m ^ n) • (⊤ : Submodule A (A ⧸ J)) := by
      intro n
      let q : Ideal A := m ^ n • ⊤
      have hq_eq : q = m ^ n := by simp [q]
      let ev : AdicCompletion m A →+* A ⧸ q :=
        { toFun := fun z => AdicCompletion.eval m A n z
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := (AdicCompletion.eval m A n).map_zero
          map_add' := (AdicCompletion.eval m A n).map_add }
      have hev_map : ev (φ y) ∈ Ideal.map ev (Ideal.map φ J) := Ideal.mem_map_of_mem ev hy_map
      rw [Ideal.map_map] at hev_map
      have hev_comp : ev.comp φ = Ideal.Quotient.mk q := by
        ext a
        exact AdicCompletion.eval_of m A n a
      rw [hev_comp] at hev_map
      have hy_sup : y ∈ J ⊔ q := by
        have hcomap : y ∈ Ideal.comap (Ideal.Quotient.mk q)
            (Ideal.map (Ideal.Quotient.mk q) J) := hev_map
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hcomap
        change y ∈ J ⊔ RingHom.ker (Ideal.Quotient.mk q) at hcomap
        rw [Ideal.mk_ker] at hcomap
        exact hcomap
      rw [hq_eq, Submodule.mem_sup] at hy_sup
      rcases hy_sup with ⟨j, hj, z, hz, rfl⟩
      have hqj : Ideal.Quotient.mk J j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
      rw [map_add, hqj, zero_add]
      have hz_smul : Ideal.Quotient.mk J z = z • (1 : A ⧸ J) := by
        simp [Algebra.smul_def]
      rw [hz_smul]
      exact Submodule.smul_mem_smul hz Submodule.mem_top
    have hzero : Ideal.Quotient.mk J y = 0 :=
      (isHausdorff_iff.mp (hHaus J hJfg)) (Ideal.Quotient.mk J y)
        (fun n => SModEq.zero.mpr (hquot_mem n))
    exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  have hEq : I = J := le_antisymm hIJ hJI
  rw [hEq]
  exact hJfg

end OMA.P_mo_417449

theorem OMA.solution : type_of% @OMA.S_mo_417449.main := by
  intro A _ _ hNoeth
  constructor
  · intro hA J _
    exact OMA.P_mo_417449.hausdorff_quotient_of_noetherian A J
  · intro hHaus
    exact OMA.P_mo_417449.noetherian_of_completion_noetherian_hausdorff A hNoeth hHaus
