import OMAStatements.S_mo_359563

/-!
# Reduction mo-359563.R1: the converse direction, split by finite and infinite fields

Credit: @survexman

The forward direction is proved here in full. Over an algebraically closed field `k` take
`A = TrivSqZeroExt k (k^2) = k[x,y]/(x,y)^2` and the modules `M_c = k^2` (`c : k`) on which `x`
acts as the nilpotent `N e0 = e1` and `y` as `c N`. Every nonzero submodule of `M_c` contains
`e1`, so `M_c` is indecomposable. `M_c` and `M_d` are not isomorphic for `c ≠ d`, because
`y - c x` kills `M_c` but not `M_d`. As `k` is infinite, `A` is representation-infinite.
Every finite-dimensional indecomposable module splits: take an eigenvalue `c` of `f`; by Fitting's
lemma every endomorphism of an indecomposable module is injective or nilpotent, so
`y (f - c)` is nilpotent for every `y` and `f - c` lies in the Jacobson radical.

What remains is the converse: a non-algebraically-closed field is not a global splitting field
of any representation-infinite finite-dimensional algebra. It is split into
* `H1`: finite fields (answered in the source by J. Rickard: second Brauer-Thrall theorem plus
  Galois descent);
* `H2`: infinite fields that are not algebraically closed (the open follow-up question).
-/

namespace OMA.R_mo_359563_R1

open OMA.S_mo_359563

private theorem splits_of_algClosed {k A : Type} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [Module.Finite k M] (hM : IsIndecomposable A M) : Splits k A M := by
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  have fit : ∀ g : Module.End A M, Function.Injective g ∨ IsNilpotent g := by
    intro g
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow g)
    have hn := hN (N+1) (by omega)
    rcases hM.2 _ _ hn with h | h
    · left
      have hi : Function.Injective (g ^ (N+1)) := LinearMap.ker_eq_bot.mp h
      rw [pow_succ, Module.End.mul_eq_comp, LinearMap.coe_comp] at hi
      exact hi.of_comp
    · right
      exact ⟨N+1, LinearMap.range_eq_bot.mp h⟩
  intro f
  haveI : Nontrivial M := hM.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrictScalars k)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hfv : f v = c • v := by
    have := Module.End.mem_eigenspace_iff.mp hv.1
    simpa using this
  refine ⟨c, ?_⟩
  rw [Ideal.mem_jacobson_iff]
  intro y
  have hnil : IsNilpotent (y * (f - c • (1 : Module.End A M))) := by
    rcases fit (y * (f - c • (1 : Module.End A M))) with h | h
    · exfalso
      apply hv0
      apply h
      simp [hfv]
    · exact h
  obtain ⟨u, hu⟩ := hnil.isUnit_add_one
  refine ⟨↑u⁻¹, ?_⟩
  rw [Submodule.mem_bot, mul_assoc, sub_eq_zero, ← mul_add_one, ← hu, Units.inv_mul]

private theorem fd_tsze (k : Type) [Field k] : FiniteDimensional k (TrivSqZeroExt k (Fin 2 → k)) :=
  inferInstanceAs (Module.Finite k (k × (Fin 2 → k)))

private theorem indec_of_smul {k : Type} [Field k] (c : k)
    [Module (TrivSqZeroExt k (Fin 2 → k)) (Fin 2 → k)]
    (hs : ∀ (a : TrivSqZeroExt k (Fin 2 → k)) (v : Fin 2 → k),
      a • v = a.fst • v + (a.snd 0 + c * a.snd 1) • ![0, v 0]) :
    IsIndecomposable (TrivSqZeroExt k (Fin 2 → k)) (Fin 2 → k) := by
  have key : ∀ N : Submodule (TrivSqZeroExt k (Fin 2 → k)) (Fin 2 → k), N ≠ ⊥ →
      (![0, 1] : Fin 2 → k) ∈ N := by
    intro N hN
    obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv0; funext i; fin_cases i <;> simp [h0, h1]
      have := N.smul_mem (TrivSqZeroExt.inl (v 1)⁻¹) hvN
      rw [hs] at this
      convert this using 1
      funext i; fin_cases i <;> simp [h0, h1]
    · have h2 := N.smul_mem (TrivSqZeroExt.inr ![1, 0]) hvN
      have h3 := N.smul_mem (TrivSqZeroExt.inl (v 0)⁻¹) h2
      rw [hs, hs] at h3
      convert h3 using 1
      funext i; fin_cases i <;> simp [h0]
  refine ⟨inferInstance, fun N₁ N₂ h => ?_⟩
  by_contra hne
  simp only [not_or] at hne
  have m1 := key N₁ hne.1
  have m2 := key N₂ hne.2
  have : (![0, 1] : Fin 2 → k) ∈ N₁ ⊓ N₂ := ⟨m1, m2⟩
  rw [h.inf_eq_bot, Submodule.mem_bot] at this
  have := congrFun this 1
  simp at this

private theorem exists_phi (k : Type) [Field k] :
    ∃ φ : k → (TrivSqZeroExt k (Fin 2 → k) →ₐ[k] Module.End k (Fin 2 → k)),
      ∀ c a v, φ c a v = a.fst • v + (a.snd 0 + c * a.snd 1) • ![0, v 0] := by
  let N : Module.End k (Fin 2 → k) :=
    { toFun := fun v => ![0, v 0]
      map_add' := by intro x y; funext i; fin_cases i <;> simp
      map_smul' := by intro r x; funext i; fin_cases i <;> simp }
  have hNN : N * N = 0 := by
    apply LinearMap.ext; intro v; funext i; fin_cases i <;> rfl
  let g : k → (Fin 2 → k) →ₗ[k] Module.End k (Fin 2 → k) := fun c =>
    ((LinearMap.proj (R := k) (φ := fun _ : Fin 2 => k) 0) + c • LinearMap.proj (R := k) (φ := fun _ : Fin 2 => k) 1).smulRight N
  have hg : ∀ c x y, g c x * g c y = 0 := by
    intro c x y
    simp only [g, LinearMap.smulRight_apply]
    rw [smul_mul_smul_comm, hNN, smul_zero]
  refine ⟨fun c => TrivSqZeroExt.liftEquivOfComm ⟨g c, hg c⟩, ?_⟩
  intro c a v
  rfl

private theorem not_iso {k : Type} [Field k]
    (inst : ∀ c : k, Module (TrivSqZeroExt k (Fin 2 → k)) (Fin 2 → k))
    (hs : ∀ (c : k) (a : TrivSqZeroExt k (Fin 2 → k)) (v : Fin 2 → k), letI := inst c; a • v = a.fst • v + (a.snd 0 + c * a.snd 1) • ![0, v 0])
    (c d : k) (hcd : c ≠ d) :
    IsEmpty (@LinearEquiv _ _ _ _ (RingHom.id _) (RingHom.id _) _ _ (Fin 2 → k) (Fin 2 → k)
      _ _ (inst c) (inst d)) := by
  refine ⟨fun e => ?_⟩
  have h := e.map_smul (TrivSqZeroExt.inr ![-c, 1]) (e.symm ![1, 0])
  have h1 := hs c (TrivSqZeroExt.inr ![-c, 1]) (e.symm ![1, 0])
  have h2 := hs d (TrivSqZeroExt.inr ![-c, 1]) ![1, 0]
  rw [h1, LinearEquiv.apply_symm_apply, h2] at h
  have := congrFun h 1
  simp at this
  exact hcd (by linear_combination this)

private theorem forward (k : Type) [Field k] [IsAlgClosed k] :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A),
      IsRepresentationInfinite k A ∧ IsGlobalSplittingField k A := by
  obtain ⟨φ, hφ⟩ := exists_phi k
  obtain ⟨inst, hs⟩ : ∃ inst : ∀ c : k, Module (TrivSqZeroExt k (Fin 2 → k)) (Fin 2 → k),
      ∀ (c : k) (a : TrivSqZeroExt k (Fin 2 → k)) (v : Fin 2 → k),
        letI := inst c; a • v = a.fst • v + (a.snd 0 + c * a.snd 1) • ![0, v 0] :=
    ⟨fun c => Module.compHom (Fin 2 → k) (φ c).toRingHom, fun c a v => hφ c a v⟩
  refine ⟨TrivSqZeroExt k (Fin 2 → k), inferInstance, inferInstance, fd_tsze k, ?_,
    fun M _ _ _ _ _ hM => splits_of_algClosed M hM⟩
  refine ⟨k, inferInstance, fun _ => Fin 2 → k, fun _ => inferInstance, inst,
    fun _ => inferInstance, fun c => ?_, fun _ => inferInstance,
    fun c => ?_, fun c d h => not_iso inst hs c d h⟩
  · letI := inst c
    refine ⟨fun r a v => ?_⟩
    rw [hs, hs]
    funext i
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  · letI := inst c
    exact indec_of_smul c (hs c)

/-- The converse over finite fields (Rickard's answer in the source). -/
def H1 : Prop := ∀ (k : Type) [Field k] [Finite k] (A : Type) [Ring A] [Algebra k A]
    [FiniteDimensional k A], IsRepresentationInfinite k A → ¬ IsGlobalSplittingField k A

/-- The converse over infinite fields that are not algebraically closed. -/
def H2 : Prop := ∀ (k : Type) [Field k] [Infinite k], ¬ IsAlgClosed k →
    ∀ (A : Type) [Ring A] [Algebra k A] [FiniteDimensional k A],
      IsRepresentationInfinite k A → ¬ IsGlobalSplittingField k A

theorem main : H1 → H2 → type_of% @OMA.S_mo_359563.main := by
  intro h1 h2 k _
  constructor
  · intro hk
    exact forward k
  · rintro ⟨A, _, _, _, hinf, hgs⟩
    by_contra hk
    rcases finite_or_infinite k with hfin | hinf'
    · exact h1 k A hinf hgs
    · exact h2 k hk A hinf hgs

end OMA.R_mo_359563_R1
