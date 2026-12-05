import OMAStatements.S_mo_339004
import Mathlib

open LinearMap
open scoped TensorProduct

private theorem splitExact (K : Type*) [Field K] (C : ℕ → Type*)
    [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (d : ∀ n, C (n+1) →ₗ[K] C n) (hs : range (d 0) = ⊤)
    (he : ∀ n, range (d (n+1)) = ker (d n)) :
    ∃ δ : ∀ n, C n →ₗ[K] C (n+1),
      d 0 ∘ₗ δ 0 = LinearMap.id ∧ ∀ n, d (n+1) ∘ₗ δ (n+1) + δ n ∘ₗ d n = LinearMap.id := by
  classical
  have surj (n : ℕ) : range (d n).rangeRestrict = ⊤ := by
    rw [range_eq_top]
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  choose s hs' using fun n => exists_rightInverse_of_surjective (d n).rangeRestrict (surj n)
  have sec (n : ℕ) (x : range (d n)) : d n (s n x) = x :=
    congrArg Subtype.val (DFunLike.congr_fun (hs' n) x)
  let p (n : ℕ) : C (n+1) →ₗ[K] C (n+1) := LinearMap.id - s n ∘ₗ (d n).rangeRestrict
  have pk (n : ℕ) (x : C (n+1)) : p n x ∈ range (d (n+1)) := by
    rw [he, mem_ker]
    change d n (x - s n ((d n).rangeRestrict x)) = 0
    rw [map_sub, sec]
    exact sub_self _
  let δ : ∀ n, C n →ₗ[K] C (n+1)
    | 0 => s 0 ∘ₗ LinearMap.codRestrict _ LinearMap.id (fun x => by rw [hs]; trivial)
    | n+1 => s (n+1) ∘ₗ LinearMap.codRestrict _ (p n) (pk n)
  have first (x : C 0) : d 0 (δ 0 x) = x := sec 0 _
  have next (n : ℕ) (x : C (n+1)) : d (n+1) (δ (n+1) x) = p n x := sec (n+1) _
  have onrange (n : ℕ) (x : C (n+1)) : δ n (d n x) = s n ((d n).rangeRestrict x) := by
    cases n with
    | zero => rfl
    | succ n =>
      change s (n+1) _ = s (n+1) _
      congr 1
      apply Subtype.ext
      change p n (d (n+1) x) = d (n+1) x
      have h : d n (d (n+1) x) = 0 := by
        apply mem_ker.mp
        rw [← he]
        exact mem_range_self _ _
      have hz : (d n).rangeRestrict (d (n+1) x) = 0 := Subtype.ext h
      change d (n+1) x - s n ((d n).rangeRestrict (d (n+1) x)) = _
      rw [hz, map_zero, sub_zero]
  refine ⟨δ, LinearMap.ext first, fun n => LinearMap.ext fun x => ?_⟩
  change d (n+1) (δ (n+1) x) + δ n (d n x) = x
  rw [next, onrange]
  exact sub_add_cancel _ _

theorem OMA.solution : type_of% @OMA.S_mo_339004.main := by
  intro K G _ _ _ _ d ε hgen hε hd hd₁ hex
  apply splitExact K (OMA.S_mo_339004.CE K G) d _ hex
  rw [LinearMap.range_eq_top]
  intro a
  refine ⟨exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K]
    (algebraMap K (UniversalEnvelopingAlgebra K G) a), ?_⟩
  rw [hε, AlgHom.commutes]
  rfl
