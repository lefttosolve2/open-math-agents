import OMAStatements.S_mo_479492

open OMA.S_mo_479492
open Module Set

namespace OMA.P_mo_479492

noncomputable def emb (i j : ℕ) : Fin 2 ↪o ℤ :=
  OrderEmbedding.ofStrictMono ![-(i : ℤ)-1, (j : ℤ)] (by
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    fin_cases k
    change -(i : ℤ)-1 < (j : ℤ)
    omega)

@[simp] lemma emb_zero (i j : ℕ) : emb i j 0 = -(i : ℤ)-1 := rfl
@[simp] lemma emb_one (i j : ℕ) : emb i j 1 = (j : ℤ) := rfl

noncomputable def bas (K : Type) [Field K] : Basis ℤ K (ℕ →₀ K) :=
  Finsupp.basisSingleOne.reindex Equiv.intEquivNat.symm

noncomputable def wedge (K : Type) [Field K] (i j : ℕ) :=
  exteriorPower.ιMulti K 2 (bas K ∘ emb i j)

noncomputable def target (K : Type) [Field K] :
    Module.Dual K (⋀[K]^2 (ℕ →₀ K)) := by
  classical
  exact ((bas K).exteriorPower 2).constr K
    (fun s => if ∃ i : ℕ, s = Set.powersetCard.ofFinEmbEquiv (emb i i) then 1 else 0)

lemma target_eval (K : Type) [Field K] (i j : ℕ) :
    target K (wedge K i j) = if i = j then 1 else 0 := by
  classical
  have h : wedge K i j =
      (bas K).exteriorPower 2 (Set.powersetCard.ofFinEmbEquiv (emb i j)) := by
    simp [wedge, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  rw [h, target, Basis.constr_basis]
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hk⟩
    have e := Set.powersetCard.ofFinEmbEquiv.injective hk
    have e0 := congrArg (fun f : Fin 2 ↪o ℤ => f 0) e
    have e1 := congrArg (fun f : Fin 2 ↪o ℤ => f 1) e
    simp only [emb_zero] at e0
    simp only [emb_one] at e1
    omega
  · rintro rfl
    exact ⟨i, rfl⟩

noncomputable def row (K : Type) [Field K]
    (z : ⋀[K]^2 (Module.Dual K (ℕ →₀ K))) (i : ℕ) : ℕ → K :=
  fun j => exteriorPower.pairingDual K (ℕ →₀ K) 2 z (wedge K i j)

lemma finite_rows (K : Type) [Field K] (z : ⋀[K]^2 (Module.Dual K (ℕ →₀ K))) :
    ∃ s : Finset (ℕ → K), ∀ i, row K z i ∈ Submodule.span K (s : Set (ℕ → K)) := by
  classical
  have hz : z ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K 2 :
      AlternatingMap K (Module.Dual K (ℕ →₀ K)) _ (Fin 2))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    let a : ℕ → K := fun j => f 1 (bas K (j : ℤ))
    let b : ℕ → K := fun j => f 0 (bas K (j : ℤ))
    refine ⟨{a,b}, fun i => ?_⟩
    have ha : a ∈ Submodule.span K (↑({a,b} : Finset (ℕ → K)) : Set (ℕ → K)) :=
      Submodule.subset_span (by simp)
    have hb : b ∈ Submodule.span K (↑({a,b} : Finset (ℕ → K)) : Set (ℕ → K)) :=
      Submodule.subset_span (by simp)
    have hr : row K (exteriorPower.ιMulti K 2 f) i =
        f 0 (bas K (-(i : ℤ)-1)) • a - f 1 (bas K (-(i : ℤ)-1)) • b := by
      funext j
      simp [row, wedge, Matrix.det_fin_two, a, b]
    rw [hr]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)
  | zero =>
    refine ⟨∅, fun i => ?_⟩
    have e : row K 0 i = 0 := by
      funext j
      simp [row]
    rw [e]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    obtain ⟨s, hs⟩ := ihx
    obtain ⟨t, ht⟩ := ihy
    refine ⟨s ∪ t, fun i => ?_⟩
    have e : row K (x+y) i = row K x i + row K y i := by
      ext j
      simp [row]
    rw [e]
    exact Submodule.add_mem _
      (Submodule.span_mono (by simp) (hs i))
      (Submodule.span_mono (by simp) (ht i))
  | smul c x hx ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun i => ?_⟩
    have e : row K (c • x) i = c • row K x i := by
      ext j
      simp [row]
    rw [e]
    exact Submodule.smul_mem _ _ (hs i)

end OMA.P_mo_479492

open OMA.P_mo_479492

theorem OMA.solution : type_of% @OMA.S_mo_479492.main := by
  intro K _ h
  classical
  obtain ⟨z, hz⟩ := h (target K)
  obtain ⟨s, hs⟩ := finite_rows K z
  let V := Submodule.span K (s : Set (ℕ → K))
  let v : ℕ → V := fun i => ⟨row K z i, hs i⟩
  have he (i j : ℕ) : row K z i j = if i = j then 1 else 0 := by
    simp only [row, hz, target_eval]
  have hi : LinearIndependent K (row K z) := by
    apply LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun i => LinearMap.proj i)
    · intro i j hij
      change row K z j i = 0
      simp [he, Ne.symm hij]
    · intro i
      change row K z i i = 1
      simp [he]
  have hv : LinearIndependent K v := LinearIndependent.of_comp V.subtype hi
  exact Module.Finite.not_linearIndependent_of_infinite v hv
