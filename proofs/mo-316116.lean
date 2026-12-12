import OMAStatements.S_mo_316116

-- Crux
-- ∀ (X : Type) [TopologicalSpace X] [Nonempty X] (q : ℕ) (b : SphereInf),
--   ¬ ∀ (w : W) (a c : Co X q), theta b (w ∘ antipode) c a = theta b w a c

open OMA.S_mo_316116
open scoped TensorProduct

noncomputable section

private theorem antipode_ne_self (b : SphereInf) : antipode b ≠ b := by
  intro h
  have hz (i : ℕ) : b.val i = 0 := by
    have hi := congrArg (fun x : SphereInf => x.val i) h
    change -(b.val i) = b.val i at hi
    linarith
  have hb := b.property.2
  simp [hz] at hb

private theorem theta_not_invariant (X : Type) [TopologicalSpace X] [Nonempty X]
    (q : ℕ) (b : SphereInf) :
    ¬ ∀ (w : W) (a c : Co X q), theta b (w ∘ antipode) c a = theta b w a c := by
  classical
  intro h
  let w : W := fun y => if y = b then 1 else 0
  let a : Co X q := fun _ => 1
  let s : C(Δ (q + q), X) := ContinuousMap.const _ (Classical.choice ‹Nonempty X›)
  have he := congrFun (h w a a) s
  change ((w ∘ antipode) b * (1 : K) * 1) = (w b * 1 * 1) at he
  simp [w, antipode_ne_self b] at he

private theorem sphere_nonempty : Nonempty SphereInf := by
  refine ⟨⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · apply (Set.finite_singleton 0).subset
    intro i hi
    by_contra h
    exact hi (if_neg h)
  · rw [tsum_eq_single 0]
    · simp
    · intro i hi
      simp [hi]

private theorem antipode_involutive : Function.Involutive antipode := by
  intro b
  apply Subtype.ext
  funext i
  exact neg_neg _

private theorem balanced_swap {X : Type} [TopologicalSpace X] {q : ℕ}
    (w : W) (a c : Co X q) :
    balancedInput (w ∘ antipode) c a = balancedInput w a c := by
  change (relations X q).mkQ (pureInput (w ∘ antipode) c a) =
    (relations X q).mkQ (pureInput w a c)
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨w, c, a, rfl⟩

private theorem act_apply (r : Cell) : act r = (r.2, r.1) := rfl

private theorem aug_apply (r : Cell) : aug r = r.1 + r.2 := rfl

private theorem boundary_apply (r : Cell) : boundary r = (r.1 + r.2, r.2 + r.1) := rfl

private theorem add_self_K (a : K) : a + a = 0 := by
  have h : (2 : K) = 0 := by decide
  rw [← two_mul, h, zero_mul]

private theorem cell_expand (r : Cell) : r = r.1 • gen + r.2 • act gen := by
  apply Prod.ext <;> simp [gen, act_apply, smul_eq_mul]

private theorem aug_boundary (r : Cell) : aug (boundary r) = 0 := by
  simp [aug_apply, boundary_apply, add_comm, add_self_K]

private theorem range_boundary : LinearMap.range boundary = LinearMap.ker aug := by
  ext r
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨s, rfl⟩
    exact aug_boundary s
  · intro hr
    rw [aug_apply] at hr
    have heq : r.1 = r.2 := calc
      r.1 = r.1 + (r.2 + r.2) := by rw [add_self_K, add_zero]
      _ = (r.1 + r.2) + r.2 := (add_assoc _ _ _).symm
      _ = r.2 := by rw [hr, zero_add]
    refine ⟨(r.1, 0), Prod.ext ?_ ?_⟩
    · simp [boundary_apply]
    · simp [boundary_apply, heq]

private theorem boundary_kernel : LinearMap.ker aug = LinearMap.ker boundary := by
  ext r
  rw [LinearMap.mem_ker, LinearMap.mem_ker, aug_apply, boundary_apply, add_comm r.2 r.1]
  constructor
  · intro h
    simp [h]
  · intro h
    exact congrArg Prod.fst h

private theorem cell_linear (B : Type) [CommRing B] [Algebra K B] (f : Cell →ₗ[K] B) :
    (∀ r, f (act r) = f r) ↔
      (∀ r, f r = aug r • f gen) ∧ (∀ r, f (boundary r) = 0) := by
  constructor
  · intro h
    have hf (r : Cell) : f r = aug r • f gen := calc
      f r = f (r.1 • gen + r.2 • act gen) := congrArg f (cell_expand r)
      _ = aug r • f gen := by rw [map_add, map_smul, map_smul, h, aug_apply, add_smul]
    exact ⟨hf, fun r => by rw [hf (boundary r), aug_boundary, zero_smul]⟩
  · rintro ⟨hf, _⟩ r
    rw [hf (act r), hf r]
    simp [aug_apply, act_apply, add_comm]

private theorem point_eq_coeff {B : Type} [CommRing B] (p : Polynomial B) :
    restrictPoint p = p.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero p).symm

private theorem proposed_eq {B : Type} [CommRing B] (p : Polynomial B) (q k : ℕ) :
    proposedSq p q k = (if k = q then coefficientSq p q k else 0) := by
  by_cases h : k = q
  · subst k
    simp [proposedSq, coefficientSq, point_eq_coeff]
  · by_cases hk : k ≤ q
    · have hp : q - k ≠ 0 := by omega
      simp [proposedSq, hk, point_eq_coeff, Polynomial.coeff_monomial, hp, h]
    · simp [proposedSq, hk, h]

private theorem expansion_coeff {A B : Type} [AddCommGroup A] [Module K A] [CommRing B]
    [Algebra K B] (F : Family A B) (hF : Equivariant F) (x : A) (q j : ℕ)
    (hj : j < 2 * q + 1) :
    (expansion F x q).coeff j = F j gen (x ⊗ₜ[K] x) := by
  classical
  rw [expansion, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simpa [Polynomial.coeff_monomial, contract] using hF j gen x x
  · intro i hi hne
    simp [Polynomial.coeff_monomial, hne]
  · simp [hj]

theorem OMA.solution : type_of% @OMA.S_mo_316116.main := by
  refine ⟨?_, cell_linear, ?_, ?_, sphere_nonempty, antipode_involutive, ?_⟩
  · refine ⟨?_, cell_expand, ?_, range_boundary, range_boundary.trans boundary_kernel⟩
    · intro a
      exact ⟨(a, 0), by simp [aug_apply]⟩
    · intro r
      refine ⟨?_, ?_, ?_⟩ <;> simp [act_apply, boundary_apply, aug_apply, add_comm]
  · intro B _ p q k
    refine ⟨?_, point_eq_coeff p, ?_, proposed_eq p q k, ?_⟩
    · intro ρ hC hX
      change ρ p = Polynomial.evalRingHom 0 p
      have he : ρ = Polynomial.evalRingHom 0 := by
        apply Polynomial.ringHom_ext
        · intro a
          simpa using hC a
        · simpa using hX
      rw [he]
    · intro hq x hx
      rw [proposed_eq, if_neg (by omega : 0 ≠ q)]
      exact Ne.symm hx
    · rw [proposed_eq]
      by_cases h : k = q <;> simp [h, eq_comm]
  · intro A B _ _ _ _ F hF x q k
    have hcontract (i : ℕ) (r : Cell) : contract F x i (act r) = contract F x i r :=
      hF i r x x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i r
      have hf := (cell_linear B (contract F x i)).mp (hcontract i)
      have hi : ¬ (i : ℤ) < 0 := by omega
      exact ⟨by simpa [mayD, contract, hi] using hf.1 r, hf.2 r⟩
    · by_cases hk : k ≤ q
      · have hi : ¬ (q : ℤ) - k < 0 := by omega
        have hj : ((q : ℤ) - k).toNat = q - k := by omega
        rw [coefficientSq, if_pos hk, maySq, mayD, if_neg hi, hj]
        exact expansion_coeff F hF x q _ (by omega)
      · have hi : (q : ℤ) - k < 0 := by omega
        simp [coefficientSq, hk, maySq, mayD, hi]
    · rw [point_eq_coeff, expansion_coeff F hF x q 0 (by omega)]
      simp [maySq, mayD]
    · intro hk hn
      rw [proposed_eq, if_neg (by omega : k ≠ q)]
      exact Ne.symm hn
  · intro X _ _ q b
    refine ⟨?_, ?_, theta_not_invariant X q b, ?_⟩
    · intros
      rfl
    · intro F
      constructor
      · intro h
        have hker : relations X q ≤ LinearMap.ker F := by
          apply Submodule.span_le.mpr
          rintro _ ⟨w, a, c, rfl⟩
          change pureInput (w ∘ antipode) a c - pureInput w c a ∈ F.ker
          rw [LinearMap.mem_ker, map_sub, h, sub_self]
        exact ⟨(relations X q).liftQ F hker, fun _ => rfl⟩
      · rintro ⟨T, hT⟩ w a c
        rw [← hT, ← hT]
        exact congrArg T (balanced_swap w a c)
    · rintro ⟨T, hT⟩
      apply theta_not_invariant X q b
      intro w a c
      rw [← hT, ← hT, balanced_swap]
