import OMAStatements.S_mo_144955
import Mathlib

-- Problem: mo-144955
-- Upstream: https://mathoverflow.net/questions/144955
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open AlgebraicGeometry CategoryTheory MvPolynomial


namespace OMA.Aux_mo_144955
open OMA.S_mo_144955
variable {K : Type} [Field K] {n : ℕ}

noncomputable def graph (s : Finset K) : Pol K n :=
  ∏ a ∈ s, (X (some 0) - C a)

noncomputable def sub (s : Finset K) (i : Fin (n + 2)) : Pol K n →ₐ[K] Pol K n :=
  aeval fun
    | none => if i.val = n + 1 then X none else graph s
    | some k => if k.val ≤ i.val then X (some k) else 0

lemma fixed (s : Finset K) (i : Fin (n + 2)) :
    sub s i (graph s) = graph s := by
  simp [graph, sub]

lemma comp (s : Finset K) {i j : Fin (n + 2)} (h : i < j) :
    (sub s i).comp (sub s j) = sub s i := by
  apply MvPolynomial.algHom_ext
  rintro (_ | k)
  · have hi : i.val ≠ n + 1 := by omega
    by_cases hj : j.val = n + 1
    · simp [sub, hj]
    · simpa [sub, hi, hj] using fixed s i
  · by_cases hk : k.val ≤ j.val
    · simp [sub, hk]
    · have hki : ¬ k.val ≤ i.val := by omega
      simp [sub, hk, hki]

noncomputable def flags (s : Finset K) (n : ℕ) : Flag K n where
  ideal i := RingHom.ker (sub s i)
  prime i := RingHom.ker_isPrime _
  strict := by
    intro i j h
    constructor
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      rw [← comp s h, AlgHom.comp_apply, hp, map_zero]
    · intro he
      have hi : i.val ≠ n + 1 := by omega
      by_cases hj : j.val = n + 1
      · have hm : X none - graph s ∈ RingHom.ker (sub s i) := by
          rw [RingHom.mem_ker, map_sub, fixed]
          simp [sub, hi]
        have hn := RingHom.mem_ker.mp (he hm)
        rw [map_sub, fixed] at hn
        have eq : (X none : Pol K n) = graph s := by
          simpa [sub, hj, sub_eq_zero] using hn
        have bad := congrArg (aeval (fun x : Coord n => if x = none then
          (∏ a ∈ s, -a) + 1 else (0 : K)) : Pol K n →ₐ[K] K) eq
        simp [graph] at bad
      · let k : Fin (n + 1) := ⟨j.val, by omega⟩
        have hk : ¬ k.val ≤ i.val := by change ¬ j.val ≤ i.val; omega
        have hm : X (some k) ∈ RingHom.ker (sub s i) := by
          simp [RingHom.mem_ker, sub, hk]
        have hn := RingHom.mem_ker.mp (he hm)
        simp [sub, k, X_ne_zero] at hn
  ambient := by
    have e : sub s (Fin.last (n + 1)) = AlgHom.id K (Pol K n) := by
      apply MvPolynomial.algHom_ext
      rintro (_ | k)
      · simp [sub]
      · simp [sub]
    rw [e]
    ext p
    simp [RingHom.mem_ker]

def point (a : K) : Coord n → K
  | none => 0
  | some k => if k.val = 0 then a else 0

lemma incidence (s : Finset K) (a : K) :
    On ((flags s n).ideal 0) (point a) ↔ a ∈ s := by
  constructor
  · intro h
    have hm : X none - graph s ∈ RingHom.ker (sub s (0 : Fin (n + 2))) := by
      rw [RingHom.mem_ker, map_sub, fixed]
      simp [sub]
    have hn := h _ hm
    by_contra ha
    have nz : ∏ b ∈ s, (a - b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr fun e => ha (e.symm ▸ hb)
    simp [graph, point, nz] at hn
  · intro ha p hp
    have hz : ∏ b ∈ s, (a - b) = 0 :=
      Finset.prod_eq_zero ha (sub_self a)
    let f : Pol K n →ₐ[K] K := aeval (point a)
    have e : f.comp (sub s (0 : Fin (n + 2))) = f := by
      apply MvPolynomial.algHom_ext
      rintro (_ | k)
      · simp [f, sub, graph, point, hz]
      · by_cases hk : k = 0
        · simp [f, sub, point, hk]
        · have hv : k.val ≠ 0 := fun h => hk (Fin.ext h)
          simp [f, sub, point, hk, hv]
    change sub s (0 : Fin (n + 2)) p = 0 at hp
    change f p = 0
    rw [← e, AlgHom.comp_apply, hp, map_zero]

end OMA.Aux_mo_144955

open OMA.S_mo_144955 OMA.Aux_mo_144955

theorem OMA.solution : type_of% @OMA.S_mo_144955.main := by
  intro K _ _ n
  constructor
  · intro F
    refine ⟨?_, ?_, ?_⟩
    · intro i
      let := F.prime i
      exact ⟨inferInstance, inferInstance⟩
    · intro i j h
      exact IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (F.strict h).le)
    · intro i x
      constructor
      · intro h
        exact ⟨Ideal.Quotient.liftₐ _ (aeval x) h, fun _ => rfl⟩
      · rintro ⟨e, he⟩ p hp
        rw [← he, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · intro P π _ _ Z hZ
    let := QuasiCompact.compactSpace_of_compactSpace π
    let : AlgebraicGeometry.IsNoetherian P :=
      { __ := LocallyOfFiniteType.isLocallyNoetherian π }
    let U : K → Set P := fun a => (atPoint π (point (n := n) a)) ⁻¹' Zᶜ
    have ho : ∀ a, IsOpen (U a) := fun a =>
      hZ.isOpen_compl.preimage (atPoint π (point (n := n) a)).continuous
    obtain ⟨s, hs⟩ := (TopologicalSpace.NoetherianSpace.isCompact (⋃ a, U a)).elim_finite_subcover
      U ho (Set.Subset.refl _)
    refine ⟨flags s n, ?_⟩
    rintro ⟨t, ht⟩
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset s
    have hm : t ∈ U a := fun h => ha ((incidence s a).mp ((ht _).mp h))
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hs (Set.mem_iUnion.mpr ⟨a, hm⟩))
    obtain ⟨hbs, hbt⟩ := Set.mem_iUnion.mp hb
    exact hbt ((ht _).mpr ((incidence s b).mpr hbs))
