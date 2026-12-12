import OMAStatements.S_mo_144955

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace OMA.S_mo_144955

/-!
For a finite set s, start with the curve on which every coordinate other
than x equals the product of x - a over a in s. Drop the equations one
by one. On the x-axis the curve cuts out precisely s. Noetherianity would
force finitely many tests on the axis to detect every failure to contain it.

An alternative degree argument uses a finite affine cover of the parameter
scheme. On each chart restrict finitely many defining equations of the
family to the axis. Their degrees in x have a common upper bound across
all charts. At any parameter, either they all vanish identically or one
nonzero equation bounds the number of roots, contradicting the same curves.
The proof below uses the topological argument.
-/

namespace AffineFlags

variable {K : Type} [Field K] {n : ℕ}

theorem geometry (F : Flag K n) : Geometry F := by
  refine ⟨fun i => ⟨(Ideal.Quotient.isDomain_iff_prime _).mpr (F.prime i), by infer_instance⟩,
    fun i j h => IsClosedImmersion.spec_of_surjective _
      (Ideal.Quotient.factor_surjective (F.strict h).le), ?_⟩
  intro i x
  constructor
  · intro h
    exact ⟨Ideal.Quotient.liftₐ (F.ideal i) (aeval x) h, fun p => rfl⟩
  · rintro ⟨e, he⟩ p hp
    rw [← he, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

noncomputable section

/-- The distinguished coordinate is free at every stage. -/
def graph (n : ℕ) (s : Finset K) : Pol K n :=
  ∏ a ∈ s, (X none - C a)

/-- Release one coordinate at a time from its graph equation. -/
def sub (s : Finset K) (i : Fin (n + 2)) : Pol K n →ₐ[K] Pol K n :=
  bind₁ fun
    | none => X none
    | some j => if j.val < i.val then X (some j) else graph n s

lemma fixed (s : Finset K) (i : Fin (n + 2)) :
    sub s i (graph n s) = graph n s := by
  simp [graph, sub]

lemma compose (s : Finset K) {i j : Fin (n + 2)} (h : i < j) :
    (sub s i).comp (sub s j) = sub s i := by
  apply MvPolynomial.algHom_ext
  rintro (_ | k)
  · simp [sub]
  · by_cases hk : k.val < j.val
    · simp [sub, hk]
    · have hi : ¬ k.val < i.val := by omega
      simpa [sub, hk, hi] using fixed s i

def pt (n : ℕ) (a : K) : Coord n → K
  | none => a
  | some _ => 0

lemma value (s : Finset K) (a : K) :
    aeval (pt n a) (graph n s) = ∏ b ∈ s, (a - b) := by
  simp [graph, pt]

lemma outside (s : Finset K) {a : K} (ha : a ∉ s) :
    aeval (pt n a) (graph n s) ≠ 0 := by
  rw [value, Finset.prod_ne_zero_iff]
  exact fun b hb => sub_ne_zero.mpr (fun e => ha (e.symm ▸ hb))

lemma equation (s : Finset K) (i : Fin (n + 2)) (k : Fin (n + 1))
    (hk : i.val ≤ k.val) :
    X (some k) - graph n s ∈ RingHom.ker (sub s i) := by
  rw [RingHom.mem_ker, map_sub, fixed]
  simp [sub, not_lt.mpr hk]

variable [Infinite K]

def exampleFlag (n : ℕ) (s : Finset K) : Flag K n where
  ideal i := RingHom.ker (sub s i)
  prime i := RingHom.ker_isPrime _
  strict := by
    intro i j hij
    refine lt_of_le_not_ge ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      calc
        sub s i p = ((sub s i).comp (sub s j)) p := by rw [compose s hij]
        _ = 0 := by rw [AlgHom.comp_apply, hp, map_zero]
    · intro h
      let k : Fin (n + 1) := ⟨i.val, by omega⟩
      have hk : k.val < j.val := hij
      have he := h (equation s i k le_rfl)
      rw [RingHom.mem_ker, map_sub, fixed, sub_eq_zero] at he
      have he' : (X (some k) : Pol K n) = graph n s := by simpa [sub, hk] using he
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset s
      apply outside (n := n) s ha
      rw [← he', aeval_X]
      rfl
  ambient := by
    have e : sub s (Fin.last (n + 1)) = AlgHom.id K (Pol K n) := by
      apply MvPolynomial.algHom_ext
      rintro (_ | k)
      · simp [sub]
      · simp only [sub, bind₁_X_right, Fin.val_last, if_pos k.isLt, AlgHom.id_apply]
    ext p
    rw [RingHom.mem_ker, e, Ideal.mem_bot]
    rfl

lemma trace_iff (s : Finset K) (a : K) :
    On ((exampleFlag n s).ideal 0) (pt n a) ↔ a ∈ s := by
  constructor
  · intro h
    by_contra ha
    have he := h _ (equation s (0 : Fin (n + 2)) 0 (by simp))
    rw [map_sub, aeval_X, sub_eq_zero] at he
    exact outside (n := n) s ha he.symm
  · intro ha p hp
    change p ∈ RingHom.ker (sub s (0 : Fin (n + 2))) at hp
    rw [RingHom.mem_ker] at hp
    have e : (aeval (pt n a)).comp (sub s (0 : Fin (n + 2))) =
        (aeval (pt n a) : Pol K n →ₐ[K] K) := by
      apply MvPolynomial.algHom_ext
      rintro (_ | k)
      · simp [sub]
      · have hg : aeval (pt n a) (graph n s) = 0 := by
          rw [value]
          exact Finset.prod_eq_zero ha (sub_self a)
        simpa [sub, pt] using hg
    exact (DFunLike.congr_fun e p).symm.trans (by rw [AlgHom.comp_apply, hp, map_zero])

end
end AffineFlags

open AffineFlags

theorem OMA.solution : type_of% @OMA.S_mo_144955.main := by
  intro K _ _ n
  refine ⟨geometry, ?_⟩
  intro P π _ _ W hW
  let Z : (Coord n → K) → Set P := fun x => (atPoint π x) ⁻¹' W
  have hZ (x) : IsClosed (Z x) := hW.preimage (atPoint π x).continuous
  let : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian π
  let : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace π
  let : AlgebraicGeometry.IsNoetherian P := AlgebraicGeometry.IsNoetherian.mk
  let U : K → Set P := fun a => (Z (pt n a))ᶜ
  obtain ⟨s, hs⟩ := (NoetherianSpace.isCompact (⋃ a, U a)).elim_finite_subcover
    U (fun a => (hZ _).isOpen_compl) (Set.Subset.refl _)
  refine ⟨exampleFlag n s, ?_⟩
  rintro ⟨t, ht⟩
  change ∀ x, t ∈ Z x ↔ On ((exampleFlag n s).ideal 0) x at ht
  have ht' (a : K) : t ∈ Z (pt n a) ↔ a ∈ s :=
    (ht _).trans (trace_iff s a)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset s
  have hmem : t ∈ U a := fun h => ha ((ht' a).mp h)
  obtain ⟨b, hb, hbt⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_iUnion.mpr ⟨a, hmem⟩))
  exact hbt ((ht' b).mpr hb)
