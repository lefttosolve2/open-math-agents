import OMAStatements.S_mo_479492
import Mathlib

namespace OMA.X_mo_479492
open Module exteriorPower

theorem part1 (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (n : ℕ) :
    Function.Bijective (exteriorPower.pairingDual R M n) := by
  classical
  have : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
  let b := (Module.Free.chooseBasis R M).reindex (Fintype.equivFin (Module.Free.ChooseBasisIndex R M))
  let B1 := (b.dualBasis).exteriorPower n
  let B2 := b.exteriorPower n
  have key : ∀ s, exteriorPower.pairingDual R M n (B1 s) = B2.dualBasis s := by
    intro s
    rw [Basis.coe_dualBasis, basis_coord, basis_apply]
    simp only [ιMultiDual, Basis.coe_dualBasis]
  have : exteriorPower.pairingDual R M n = (B1.equiv B2.dualBasis (Equiv.refl _) : _ →ₗ[R] _) := by
    apply B1.ext
    intro s
    rw [key]
    simp
  rw [this]
  exact (B1.equiv B2.dualBasis (Equiv.refl _)).bijective


section
variable (K : Type) [Field K] {M : Type} [AddCommGroup M] [Module K M]

theorem radical_fin (x : ⋀[K]^2 (Dual K M)) : ∃ s : Finset (Dual K M), ∀ v : M, (∀ f ∈ s, f v = 0) →
    ∀ w : M, pairingDual K M 2 x (ιMulti K 2 ![v, w]) = 0 := by
  classical
  have hx : x ∈ Submodule.span K (Set.range (ιMulti K 2)) := by rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    refine ⟨{f 0, f 1}, fun v hv w => ?_⟩
    have h0 := hv (f 0) (by simp)
    have h1 := hv (f 1) (by simp)
    rw [pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
    simp [h0, h1]
  | zero => exact ⟨∅, fun v _ w => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨s, hs⟩ := ha; obtain ⟨t, ht⟩ := hb
    refine ⟨s ∪ t, fun v hv w => ?_⟩
    rw [map_add, LinearMap.add_apply, hs v (fun f hf => hv f (Finset.mem_union_left _ hf)) w,
      ht v (fun f hf => hv f (Finset.mem_union_right _ hf)) w, add_zero]
  | smul c a _ ha =>
    obtain ⟨s, hs⟩ := ha
    exact ⟨s, fun v hv w => by rw [map_smul, LinearMap.smul_apply, hs v hv w, smul_zero]⟩

theorem exists_ker (hM : ¬ Module.Finite K M) (s : Finset (Dual K M)) :
    ∃ v : M, v ≠ 0 ∧ ∀ f ∈ s, f v = 0 := by
  let Φ : M →ₗ[K] (s → K) := LinearMap.pi (fun f : s => f.1)
  by_contra h
  push Not at h
  apply hM
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    obtain ⟨f, hf, hfv⟩ := h v hv0
    have := congrFun (LinearMap.mem_ker.mp hv) ⟨f, hf⟩
    exact hfv (by simpa [Φ] using this)
  exact Module.Finite.of_injective Φ hinj

variable (ι : Type)

noncomputable def μ : (ι × Bool →₀ K) →ₗ[K] (ι × Bool →₀ K) →ₗ[K] K :=
  Finsupp.lsum K (fun p => if p.2 then LinearMap.smulRight LinearMap.id (Finsupp.lapply (p.1, false)) else 0)

theorem μ_single_true (j : ι) (y : ι × Bool →₀ K) : μ K ι (Finsupp.single (j, true) 1) y = y (j, false) := by
  simp [μ]

theorem μ_single_false (j : ι) (y : ι × Bool →₀ K) : μ K ι (Finsupp.single (j, false) 1) y = 0 := by
  simp [μ]

theorem μ_false (j : ι) (x : ι × Bool →₀ K) : μ K ι x (Finsupp.single (j, false) 1) = x (j, true) := by
  classical
  have : (μ K ι).flip (Finsupp.single (j, false) 1) = Finsupp.lapply (j, true) := by
    apply Finsupp.lhom_ext
    rintro ⟨i, b⟩ c
    cases b <;> simp [μ, Finsupp.single_apply] <;> split_ifs <;> simp_all
  exact LinearMap.congr_fun this x

theorem μ_true (j : ι) (x : ι × Bool →₀ K) : μ K ι x (Finsupp.single (j, true) 1) = 0 := by
  classical
  have : (μ K ι).flip (Finsupp.single (j, true) 1) = 0 := by
    apply Finsupp.lhom_ext
    rintro ⟨i, b⟩ c
    cases b <;> simp [μ, Finsupp.single_apply]
  exact LinearMap.congr_fun this x

noncomputable def A : (ι × Bool →₀ K) [⋀^Fin 2]→ₗ[K] K where
  toFun v := μ K ι (v 0) (v 1) - μ K ι (v 1) (v 0)
  map_update_add' := by
    intro _ m i x y
    fin_cases i <;> simp [Function.update] <;> ring
  map_update_smul' := by
    intro _ m i c x
    fin_cases i <;> simp [Function.update] <;> ring
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    fin_cases i <;> fin_cases j <;> simp_all

theorem A_apply (v w : ι × Bool →₀ K) : A K ι ![v, w] = μ K ι v w - μ K ι w v := rfl

theorem A_nondeg (v : ι × Bool →₀ K) (hv : v ≠ 0) : ∃ w, A K ι ![v, w] ≠ 0 := by
  obtain ⟨⟨j, b⟩, hjb⟩ : ∃ p, v p ≠ 0 := by
    by_contra h; push Not at h; exact hv (Finsupp.ext h)
  cases b
  · refine ⟨Finsupp.single (j, true) 1, ?_⟩
    rw [A_apply, μ_true, μ_single_true]; simpa using hjb
  · refine ⟨Finsupp.single (j, false) 1, ?_⟩
    rw [A_apply, μ_false, μ_single_false]; simpa using hjb

theorem part2 {M : Type} [AddCommGroup M] [Module K M] (hM : ¬ Module.Finite K M) :
    ¬ Function.Surjective (pairingDual K M 2) := by
  classical
  intro hsurj
  let b := Module.Free.chooseBasis K M
  have hinf : Infinite (Module.Free.ChooseBasisIndex K M) := by
    by_contra h; rw [not_infinite_iff_finite] at h; exact hM (Module.Finite.of_basis b)
  have hcard : Cardinal.mk (Module.Free.ChooseBasisIndex K M × Bool) =
      Cardinal.mk (Module.Free.ChooseBasisIndex K M) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk _)
      (le_trans (by exact_mod_cast (Cardinal.nat_lt_aleph0 2).le) (Cardinal.aleph0_le_mk _)) (by norm_num)
  obtain ⟨σ⟩ := Cardinal.eq.1 hcard
  let e : M ≃ₗ[K] (Module.Free.ChooseBasisIndex K M × Bool →₀ K) :=
    b.repr.trans (Finsupp.domLCongr σ.symm)
  let ω : Dual K (⋀[K]^2 M) :=
    alternatingMapLinearEquiv ((A K (Module.Free.ChooseBasisIndex K M)).compLinearMap e.toLinearMap)
  obtain ⟨x, hx⟩ := hsurj ω
  obtain ⟨s, hs⟩ := radical_fin K x
  obtain ⟨v, hv0, hv⟩ := exists_ker K hM s
  have hev : e v ≠ 0 := by
    intro h; apply hv0; simpa using congrArg e.symm h
  obtain ⟨w', hw'⟩ := A_nondeg K _ (e v) hev
  apply hw'
  have := hs v hv (e.symm w')
  rw [hx] at this
  simp only [ω, alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.compLinearMap_apply] at this
  convert this using 2
  ext i : 1
  fin_cases i <;> simp

end

end OMA.X_mo_479492

theorem OMA.solution : type_of% @OMA.S_mo_479492.main :=
  ⟨fun R _ M _ _ _ _ n => OMA.X_mo_479492.part1 R M n,
   fun K M _ _ _ hM => OMA.X_mo_479492.part2 K hM⟩
