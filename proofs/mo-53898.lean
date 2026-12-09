import OMAStatements.S_mo_53898

open OMA.S_mo_53898
open scoped Classical

namespace Aux53898

lemma finrank_W (n : ℕ) :
    Module.finrank ℝ (AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3)) = Nat.choose n 3 := by
  have e := exteriorPower.alternatingMapLinearEquiv (R := ℝ) (M := Fin n → ℝ) (N := ℝ) (n := 3)
  rw [e.finrank_eq]
  have h1 : Module.finrank ℝ (⋀[ℝ]^3 (Fin n → ℝ) →ₗ[ℝ] ℝ) = Module.finrank ℝ (⋀[ℝ]^3 (Fin n → ℝ)) :=
    Subspace.dual_finrank_eq
  rw [h1, exteriorPower.finrank_eq]
  simp

/-- values on basis triples -/
noncomputable def evR (n : ℕ) : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3) →ₗ[ℝ] ((Fin 3 → Fin n) → ℝ) where
  toFun ψ t := ψ (fun r => Pi.single (t r) 1)
  map_add' ψ ψ' := by
    ext t
    simp
  map_smul' c ψ := by
    ext t
    simp

lemma evR_inj (n : ℕ) : Function.Injective (evR n) := by
  intro ψ ψ' h
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℝ (Fin n))
  intro v
  have := congrFun h v
  simpa [evR, Pi.basisFun_apply] using this

lemma choose_gt (n : ℕ) (hn : 9 ≤ n) : n * n < Nat.choose n 3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.choose_succ_succ' n 2]
    have h2 : 2 * n + 1 ≤ Nat.choose n 2 := by
      rw [Nat.choose_two_right]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : m + 9 - 1 = m + 8 := by omega
      rw [this]
      nlinarith
    nlinarith

/-- the orbit map `g ↦ (φ ∘ g)` read on basis triples -/
noncomputable def orb {n : ℕ} (φ : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3)) :
    (Fin n × Fin n → ℝ) → ((Fin 3 → Fin n) → ℝ) :=
  fun g t => φ (fun r => fun i => g (i, t r))

lemma orb_eq {n : ℕ} (φ : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3)) (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    evR n (φ.compLinearMap g) = orb φ (fun p => (LinearMap.toMatrix' g) p.1 p.2) := by
  ext t
  simp only [evR, orb, LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.compLinearMap_apply]
  congr 1

lemma expand {n : ℕ} (φ : MultilinearMap ℝ (fun _ : Fin 3 => Fin n → ℝ) ℝ) (v : Fin 3 → Fin n → ℝ) :
    φ v = ∑ s : Fin 3 → Fin n, (∏ r, v r (s r)) * φ (fun r => Pi.single (s r) 1) := by
  have hv : v = fun r => ∑ j, v r j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
    funext r
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [MultilinearMap.map_sum (f := φ) (g := fun r j => v r j • (Pi.single j (1 : ℝ) : Fin n → ℝ))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MultilinearMap.map_smul_univ]
  simp

lemma orb_contDiff {n : ℕ} (φ : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3)) : ContDiff ℝ 1 (orb φ) := by
  refine contDiff_pi.2 fun t => ?_
  have h : (fun g : Fin n × Fin n → ℝ => orb φ g t) = fun g =>
      ∑ s : Fin 3 → Fin n, (∏ r, g (s r, t r)) * φ (fun r => Pi.single (s r) 1) := by
    funext g
    exact expand φ.toMultilinearMap _
  show ContDiff ℝ 1 fun g : Fin n × Fin n → ℝ => orb φ g t
  rw [h]
  exact ContDiff.sum fun s _ =>
    (contDiff_prod fun r _ => contDiff_apply ℝ ℝ (s r, t r)).mul contDiff_const

lemma dimH_orb {n : ℕ} (φ : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3)) :
    dimH (Set.range (orb φ)) ≤ (n * n : ℕ) := by
  have h := orb_contDiff φ
  have hl : LocallyLipschitz (orb φ) := h.locallyLipschitz
  have h2 := dimH_range_le_of_locally_lipschitzOn (f := orb φ) (fun x => by
    obtain ⟨K, t, ht, hK⟩ := hl x
    exact ⟨K, t, ht, hK⟩)
  refine h2.trans ?_
  rw [Real.dimH_univ_pi]
  simp [Fintype.card_prod]

lemma dimH_range_evR (n : ℕ) :
    dimH ((LinearMap.range (evR n) : Submodule ℝ ((Fin 3 → Fin n) → ℝ)) : Set ((Fin 3 → Fin n) → ℝ)) =
      (Nat.choose n 3 : ℕ) := by
  set K := LinearMap.range (evR n) with hK
  have h1 := (K.subtypeₗᵢ).isometry.dimH_image Set.univ
  have h2 : (K.subtypeₗᵢ) '' (Set.univ : Set K) = (K : Set ((Fin 3 → Fin n) → ℝ)) := by
    ext y
    simp
  rw [h2] at h1
  rw [h1, Real.dimH_univ_eq_finrank (E := K)]
  have h3 : Module.finrank ℝ K = Nat.choose n 3 := by
    rw [hK, LinearMap.finrank_range_of_inj (evR_inj n), finrank_W]
  rw [h3]

end Aux53898

theorem OMA.solution : type_of% @OMA.S_mo_53898.main := by
  intro n hn F
  by_contra hcon
  push Not at hcon
  have hcover : ((LinearMap.range (Aux53898.evR n) : Submodule ℝ ((Fin 3 → Fin n) → ℝ)) :
      Set ((Fin 3 → Fin n) → ℝ)) ⊆ ⋃ φ ∈ (F : Set (AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3))),
        Set.range (Aux53898.orb φ) := by
    rintro y ⟨ψ, rfl⟩
    obtain ⟨φ, hφ, g, hg⟩ := hcon ψ
    simp only [Set.mem_iUnion]
    refine ⟨φ, hφ, ?_⟩
    rw [hg]
    exact ⟨_, (Aux53898.orb_eq φ (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).symm⟩
  have h1 := dimH_mono hcover
  rw [Aux53898.dimH_range_evR, dimH_bUnion F.finite_toSet.countable] at h1
  have h2 : (⨆ φ ∈ (F : Set (AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 3))),
      dimH (Set.range (Aux53898.orb φ))) ≤ ((n * n : ℕ) : ENNReal) :=
    iSup₂_le fun φ _ => Aux53898.dimH_orb φ
  have h3 := h1.trans h2
  have h4 : Nat.choose n 3 ≤ n * n := by exact_mod_cast h3
  exact absurd (Aux53898.choose_gt n hn) (not_lt.2 h4)
