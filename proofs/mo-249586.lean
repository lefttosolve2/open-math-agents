import OMAStatements.S_mo_249586

namespace OMA.X_mo_249586

open OMA.S_mo_249586

/-- The abelianization map with coefficients in a commutative ring. -/
def ab (R : Type) [CommRing R] (g : ℕ) : SurfaceGroup g →* Multiplicative (Generator g → R) :=
  PresentedGroup.toGroup (f := fun x => Multiplicative.ofAdd (Pi.single x (1 : R))) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    unfold surfaceRelator
    rw [map_list_prod]
    apply List.prod_eq_one
    intro y hy
    simp only [List.map_ofFn, List.mem_ofFn] at hy
    obtain ⟨i, rfl⟩ := hy
    simp only [Function.comp_apply, map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_comm (Multiplicative.ofAdd _) (Multiplicative.ofAdd _)]
    group)

lemma ab_of (R : Type) [CommRing R] (g : ℕ) (x : Generator g) :
    ab R g (PresentedGroup.of x) = Multiplicative.ofAdd (Pi.single x (1 : R)) :=
  PresentedGroup.toGroup.of _

end OMA.X_mo_249586


open OMA.S_mo_249586 OMA.X_mo_249586 in
theorem OMA.solution : type_of% @OMA.S_mo_249586.main := by
  intro g hg
  have g0 : 0 < g := by omega
  let a : Generator g := ((0 : Fin 2), ⟨0, g0⟩)
  let b : Generator g := ((1 : Fin 2), ⟨0, g0⟩)
  have hab : a ≠ b := by simp [a, b]
  let x : ℕ → SurfaceGroup g := fun k => PresentedGroup.of a * PresentedGroup.of b ^ k
  have hx : ∀ k, Multiplicative.toAdd (ab ℤ g (x k)) = Pi.single a 1 + (k : ℤ) • Pi.single b 1 := by
    intro k
    simp [x, map_mul, map_pow, ab_of]
  constructor
  · refine Set.infinite_of_injective_forall_mem (f := x) ?_ ?_
    · intro k l hkl
      have := congrArg (fun y => Multiplicative.toAdd (ab ℤ g y) b) hkl
      simp only [hx] at this
      simpa [Pi.single_apply, hab, hab.symm] using this
    · intro k y n hn hyn
      have := congrArg (fun y => Multiplicative.toAdd (ab ℤ g y) a) hyn
      simp only [hx, map_pow, toAdd_pow] at this
      simp [Pi.single_apply, hab, hab.symm] at this
      have h1 : (n : ℤ) ∣ 1 := ⟨_, this.symm⟩
      have : (n : ℤ) ≤ 1 := Int.le_of_dvd one_pos h1
      omega
  constructor
  · refine ⟨fun i => PresentedGroup.of (finProdFinEquiv.symm i), ?_⟩
    have : Set.range (fun i : Fin (2 * g) => (PresentedGroup.of (finProdFinEquiv.symm i) :
        SurfaceGroup g)) = Set.range PresentedGroup.of := by
      ext y; constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨finProdFinEquiv j, by simp⟩
    rw [this, PresentedGroup.closure_range_of]
  · rintro n ⟨f, hf⟩
    let v : Fin n → (Generator g → ZMod 2) := fun i => Multiplicative.toAdd (ab (ZMod 2) g (f i))
    let S := Submodule.span (ZMod 2) (Set.range v)
    let H : Subgroup (SurfaceGroup g) :=
      (AddSubgroup.toSubgroup (S.toAddSubgroup)).comap (ab (ZMod 2) g)
    have hH : Subgroup.closure (Set.range f) ≤ H := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [hf] at hH
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) (Generator g)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have := hH (Subgroup.mem_top (PresentedGroup.of j))
      simpa [H, ab_of] using this
    have h1 := finrank_range_le_card (R := ZMod 2) v
    change Module.finrank (ZMod 2) S ≤ _ at h1
    rw [hS, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    simpa [Fintype.card_prod, Fintype.card_fin] using h1
