import OMAStatements.S_mo_339004
import Mathlib

namespace OMA.P339004

universe w

theorem exists_section {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    ∃ g : W →ₗ[K] V, ∀ y ∈ LinearMap.range f, f (g y) = y := by
  obtain ⟨g1, hg1⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := LinearMap.exists_extend g1
  refine ⟨g, ?_⟩
  intro y hy
  have h1 : g y = g1 ⟨y, hy⟩ := LinearMap.congr_fun hg ⟨y, hy⟩
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg1 ⟨y, hy⟩)
  rw [h1]
  exact h2

theorem split_exact {K : Type w} [Field K] (C : ℕ → Type w) [∀ n, AddCommGroup (C n)]
    [∀ n, Module K (C n)] (d : ∀ n, C (n + 1) →ₗ[K] C n)
    (h0 : Function.Surjective (d 0))
    (hex : ∀ n, LinearMap.range (d (n + 1)) = LinearMap.ker (d n)) :
    ∃ δ : ∀ n, C n →ₗ[K] C (n + 1),
      d 0 ∘ₗ δ 0 = LinearMap.id ∧
      ∀ n, d (n + 1) ∘ₗ δ (n + 1) + δ n ∘ₗ d n = LinearMap.id := by
  classical
  choose s hs using fun n => exists_section (d n)
  obtain ⟨δ, hδ0, hδs⟩ : ∃ δ : ∀ n, C n →ₗ[K] C (n + 1), δ 0 = s 0 ∧
      ∀ n, δ (n + 1) = s (n + 1) ∘ₗ (LinearMap.id - δ n ∘ₗ d n) :=
    ⟨fun n => Nat.rec (motive := fun n => C n →ₗ[K] C (n + 1)) (s 0)
      (fun n δn => s (n + 1) ∘ₗ (LinearMap.id - δn ∘ₗ d n)) n, rfl, fun n => rfl⟩
  have P0 : ∀ y, d 0 (δ 0 y) = y := by
    intro y
    rw [hδ0]
    obtain ⟨z, rfl⟩ := h0 y
    exact hs 0 _ (LinearMap.mem_range_self _ z)
  have A : ∀ n x, d n (δ n (d n x)) = d n x := by
    intro n x
    cases n with
    | zero => exact P0 _
    | succ m =>
      rw [hδs]
      have hz : d m (d (m + 1) x) = 0 := by
        have hmem : d (m + 1) x ∈ LinearMap.ker (d m) := by
          rw [← hex m]
          exact LinearMap.mem_range_self _ x
        exact hmem
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hz, map_zero,
        sub_zero]
      exact hs (m + 1) _ (LinearMap.mem_range_self _ x)
  refine ⟨δ, LinearMap.ext P0, fun n => LinearMap.ext fun x => ?_⟩
  rw [hδs]
  have hmem : x - δ n (d n x) ∈ LinearMap.range (d (n + 1)) := by
    rw [hex n, LinearMap.mem_ker, map_sub, A n x, sub_self]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [hs (n + 1) _ hmem]
  exact sub_add_cancel _ _

theorem surj_of_one {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (f : M →ₗ[K] K)
    (y : M) (hy : f y = 1) : Function.Surjective f := by
  intro c
  exact ⟨c • y, by rw [map_smul, hy, smul_eq_mul, mul_one]⟩

end OMA.P339004

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_339004.main := by
  intro K G _ _ _ _ d ε _ h0 _ _ hex
  have hsurj : Function.Surjective (d 0) :=
    OMA.P339004.surj_of_one (d 0)
      (exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K]
        (1 : UniversalEnvelopingAlgebra K G))
      (by rw [h0, map_one])
  exact OMA.P339004.split_exact (OMA.S_mo_339004.CE K G) d hsurj hex
