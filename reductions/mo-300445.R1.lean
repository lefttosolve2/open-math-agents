import OMAStatements.S_mo_300445

-- Reduction mo-300445.R1 of Torsion in a tensor product over a group ring
-- Credit: @para1lel
-- The balancing relations are presented by a linear map on finitely supported tensors.

namespace OMA.R_mo_300445_R1

open scoped TensorProduct
open OMA.S_mo_300445 (Completed groupElement balancedRelations)

/-- The coefficient tensor has no p-torsion before any balancing relations are imposed. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G],
    Function.Injective
      (fun x : Completed (PadicInt p) G ⊗[PadicInt p] Completed (PadicInt p) G => p • x)

/-- A relation among the balancing generators modulo p lifts to an integral relation. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
    (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) →
    ∀ (Γ : Subgroup G) [Group.FG Γ], Dense (Γ : Set G) →
      let T := Completed (PadicInt p) G ⊗[PadicInt p] Completed (PadicInt p) G
      ∀ d : (Γ →₀ T) →ₗ[PadicInt p] T,
        (∀ (γ : Γ) (a b : Completed (PadicInt p) G),
          d (Finsupp.single γ (a ⊗ₜ[PadicInt p] b)) =
            ((a * groupElement (PadicInt p) (γ : G)) ⊗ₜ[PadicInt p] b) -
            (a ⊗ₜ[PadicInt p] (groupElement (PadicInt p) (γ : G) * b))) →
        ∀ w : Γ →₀ T, (∃ x : T, d w = p • x) →
          ∃ v q : Γ →₀ T, d v = 0 ∧ w = v + p • q

section

private theorem exists_balanceOperator
    (R A ι : Type) [CommRing R] [Ring A] [Algebra R A] (g : ι → A) :
    ∃ d : (ι →₀ (A ⊗[R] A)) →ₗ[R] (A ⊗[R] A),
      ∀ (i : ι) (a b : A), d (Finsupp.single i (a ⊗ₜ[R] b)) =
        ((a * g i) ⊗ₜ[R] b) - (a ⊗ₜ[R] (g i * b)) := by
  classical
  let balance (i : ι) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) :=
    TensorProduct.map (LinearMap.mulRight R (g i)) (LinearMap.id : A →ₗ[R] A) -
    TensorProduct.map (LinearMap.id : A →ₗ[R] A) (LinearMap.mulLeft R (g i))
  refine ⟨Finsupp.lsum R balance, fun i a b => ?_⟩
  simp [balance, Finsupp.lsum_single]

private theorem range_eq_balancedRelations
    (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
    (d : (Γ →₀ (Completed R G ⊗[R] Completed R G)) →ₗ[R] (Completed R G ⊗[R] Completed R G))
    (hd : ∀ (γ : Γ) (a b : Completed R G),
      d (Finsupp.single γ (a ⊗ₜ[R] b)) =
        ((a * groupElement R (γ : G)) ⊗ₜ[R] b) -
        (a ⊗ₜ[R] (groupElement R (γ : G) * b))) :
    LinearMap.range d = balancedRelations R Γ := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    induction w using Finsupp.induction with
    | zero => simp
    | single_add γ t f _ ht ih =>
      rw [map_add]
      refine Submodule.add_mem _ ?_ ih
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [hd]
        exact Submodule.subset_span ⟨a, b, γ, rfl⟩
      | add t₁ t₂ h₁ h₂ =>
        rw [Finsupp.single_add, map_add]
        exact Submodule.add_mem _ h₁ h₂
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, γ, rfl⟩
    exact ⟨Finsupp.single γ (a ⊗ₜ[R] b), hd γ a b⟩

private theorem all_nsmul_of_prime_nsmul (p : ℕ) [Fact p.Prime]
    {T : Type} [AddCommGroup T] [Module (PadicInt p) T] (S : Submodule (PadicInt p) T)
    (hpS : ∀ x : T, p • x ∈ S → x ∈ S) :
    ∀ (n : ℕ) (x : T), 0 < n → n • x ∈ S → x ∈ S := by
  have hp : p.Prime := Fact.out
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hn hx
    by_cases hdiv : p ∣ n
    · obtain ⟨k, rfl⟩ := hdiv
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hkn : k < p * k := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
      apply ih k hkn x hk
      apply hpS
      simpa only [Nat.mul_comm p k, mul_nsmul] using hx
    · have hu : IsUnit (n : PadicInt p) :=
        PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
          (hp.coprime_iff_not_dvd.mpr hdiv))
      exact (S.smul_mem_iff_of_isUnit hu).mp (by simpa only [Nat.cast_smul_eq_nsmul] using hx)

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_300445.main := by
  intro hfree hlift p _ G _ _ _ _ _ _ hpro Γ _ hdense
  classical
  let R := PadicInt p
  let A : Type := Completed R G
  let T := A ⊗[R] A
  obtain ⟨d, hd⟩ := exists_balanceOperator R A Γ (fun γ => groupElement R (γ : G))
  rw [← range_eq_balancedRelations R Γ d hd]
  refine all_nsmul_of_prime_nsmul (T := T) p (show Submodule (PadicInt p) T from d.range) ?_
  rintro x ⟨w, hw⟩
  obtain ⟨v, q, hv, hq⟩ := hlift p G hpro Γ hdense d hd w ⟨x, hw⟩
  refine ⟨q, hfree p G ?_⟩
  calc
    p • d q = d w := by rw [hq, map_add, hv, zero_add, map_nsmul]
    _ = p • x := hw

end OMA.R_mo_300445_R1
