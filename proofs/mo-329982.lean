import OMAStatements.S_mo_329982

namespace OMA.P_mo_329982

open OMA.S_mo_329982
open scoped TensorProduct

/-! ## Part 1: Over a PID, Every Nontrivial f.g. Projective Module is Free of Positive Rank -/

private theorem part1_proof : part1_pid_fg_projective_tensor_free := by
  intro R P _ _ _ _ _ _ _ _
  have htf : Module.IsTorsionFree R P := by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (Finsupp.linearCombination R (id : P → P)) LinearMap.id
      (fun x => ⟨Finsupp.single x 1, by simp⟩)
    have hsinj : Function.Injective s :=
      Function.LeftInverse.injective (g := Finsupp.linearCombination R (id : P → P))
        (fun x => LinearMap.congr_fun hs x)
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hrx => ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      apply hsinj
      rw [map_zero]
      ext i
      have h0 : (s (r • x)) i = 0 := by rw [hrx, map_zero, Finsupp.zero_apply]
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hr
  have hfree : Module.Free R P := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex R P
  let b := Module.Free.chooseBasis R P
  let d := Fintype.card ι
  have heq : P ≃ₗ[R] (Fin d → R) :=
    b.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin ι).symm)
  have hd : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    have hsub : Subsingleton (Fin d → R) := by
      rw [hd0]
      infer_instance
    have hsubP : Subsingleton P := heq.toEquiv.subsingleton
    exact not_subsingleton P hsubP
  refine ⟨R, inferInstance, inferInstance, d, inferInstance, inferInstance, hd,
    ⟨(TensorProduct.rid R P).trans heq⟩⟩

/-! ## Part 2: `P ⊗[R] Q ≃ₗ[R] (Fin 1 → R)` Implies `P` is f.g. Projective -/

private theorem exists_fin_sum_tmul
    {R P Q : Type} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (w : P ⊗[R] Q) :
    ∃ (m : ℕ) (p : Fin m → P) (q : Fin m → Q), w = ∑ i : Fin m, p i ⊗ₜ[R] q i := by
  induction w using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul x y =>
    exact ⟨1, fun _ => x, fun _ => y, by simp⟩
  | add w₁ w₂ h₁ h₂ =>
    rcases h₁ with ⟨m₁, p₁, q₁, rfl⟩
    rcases h₂ with ⟨m₂, p₂, q₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.append p₁ p₂, Fin.append q₁ q₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.append_right]

private theorem part2_proof : part2_tensor_rank_one_fg_projective := by
  intro R P Q _ _ _ _ _ ⟨e0⟩
  let e : (P ⊗[R] Q) ≃ₗ[R] R := e0.trans (LinearEquiv.funUnique (Fin 1) R R)
  rcases exists_fin_sum_tmul (e.symm (1 : R)) with ⟨m, p, q, hw⟩
  let Φ : P ≃ₗ[R] (P ⊗[R] (P ⊗[R] Q)) :=
    (TensorProduct.rid R P).symm.trans (TensorProduct.congr (LinearEquiv.refl R P) e.symm)
  let τ : (P ⊗[R] (P ⊗[R] Q)) ≃ₗ[R] (P ⊗[R] (P ⊗[R] Q)) :=
    (TensorProduct.assoc R P P Q).symm.trans
      ((TensorProduct.congr (TensorProduct.comm R P P) (LinearEquiv.refl R Q)).trans
        (TensorProduct.assoc R P P Q))
  have hτ_tmul : ∀ (a b : P) (c : Q),
      τ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = b ⊗ₜ[R] (a ⊗ₜ[R] c) := fun _ _ _ => rfl
  have hτ_inv : ∀ z : P ⊗[R] (P ⊗[R] Q), τ (τ z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, hy₁, hy₂]
      | tmul b c =>
        rw [hτ_tmul, hτ_tmul]
  let u : P →ₗ[R] P := (Φ.symm.toLinearMap.comp τ.toLinearMap).comp Φ.toLinearMap
  have hu_inv : ∀ x : P, u (u x) = x := by
    intro x
    change Φ.symm (τ (Φ (Φ.symm (τ (Φ x))))) = x
    rw [Φ.apply_symm_apply, hτ_inv, Φ.symm_apply_apply]
  let α : (Fin m → R) →ₗ[R] P :=
    { toFun := fun v => ∑ i : Fin m, v i • p i
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  let β : P →ₗ[R] (Fin m → R) :=
    { toFun := fun x i => e (x ⊗ₜ[R] q i)
      map_add' := fun x₁ x₂ => by
        ext i
        simp [TensorProduct.add_tmul]
      map_smul' := fun r x => by
        ext i
        change e ((r • x) ⊗ₜ[R] q i) = r * e (x ⊗ₜ[R] q i)
        rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul] }
  have hαβ : ∀ x : P, α (β x) = u x := by
    intro x
    have hΦx : Φ x = ∑ i : Fin m, x ⊗ₜ[R] (p i ⊗ₜ[R] q i) := by
      change x ⊗ₜ[R] e.symm (1 : R) = _
      rw [hw, TensorProduct.tmul_sum]
    have hτΦx : τ (Φ x) = ∑ i : Fin m, p i ⊗ₜ[R] (x ⊗ₜ[R] q i) := by
      rw [hΦx, map_sum]
      refine Finset.sum_congr rfl fun i _ => hτ_tmul x (p i) (q i)
    have hu_eq : u x = ∑ i : Fin m, e (x ⊗ₜ[R] q i) • p i := by
      change Φ.symm (τ (Φ x)) = _
      rw [hτΦx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (TensorProduct.rid R P) (p i ⊗ₜ[R] e (x ⊗ₜ[R] q i)) = _
      simp [TensorProduct.rid_tmul]
    exact hu_eq.symm
  have hsplit : (u.comp α).comp β = LinearMap.id := by
    ext x
    change u (α (β x)) = x
    rw [hαβ x, hu_inv x]
  have hfin : Module.Finite R P :=
    Module.Finite.of_surjective (u.comp α)
      (Function.RightInverse.surjective (fun x => LinearMap.congr_fun hsplit x))
  have hproj : Module.Projective R P :=
    Module.Projective.of_split β (u.comp α) hsplit
  exact ⟨hfin, hproj⟩

/-! ## Part 3: Generic Rank Divisibility over `FractionRing R` -/

private noncomputable def tensorFinEquiv
    (R K : Type) [CommRing R] [CommRing K] [Algebra R K] (d : ℕ) :
    (K ⊗[R] (Fin d → R)) ≃ₗ[K] (Fin d → K) := by
  let fwd0 : K →ₗ[K] (Fin d → R) →ₗ[R] (Fin d → K) :=
    { toFun := fun c =>
        { toFun := fun f i => algebraMap R K (f i) * c
          map_add' := fun f g => by
            ext i
            simp [map_add, add_mul]
          map_smul' := fun r f => by
            ext i
            simp [Algebra.smul_def, mul_assoc] }
      map_add' := fun c₁ c₂ =>
        LinearMap.ext fun f => funext fun i => by
          change algebraMap R K (f i) * (c₁ + c₂) =
            algebraMap R K (f i) * c₁ + algebraMap R K (f i) * c₂
          ring
      map_smul' := fun s c =>
        LinearMap.ext fun f => funext fun i => by
          change algebraMap R K (f i) * (s * c) = s * (algebraMap R K (f i) * c)
          ring }
  let fwd : (K ⊗[R] (Fin d → R)) →ₗ[K] (Fin d → K) :=
    TensorProduct.AlgebraTensorModule.lift fwd0
  let bwd : (Fin d → K) →ₗ[K] (K ⊗[R] (Fin d → R)) :=
    { toFun := fun g => ∑ i : Fin d, g i ⊗ₜ[R] Pi.single (M := fun _ : Fin d => R) i (1 : R)
      map_add' := fun g₁ g₂ => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun s g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (TensorProduct.smul_tmul' s (g i) (Pi.single (M := fun _ : Fin d => R) i (1 : R))).symm }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine LinearMap.ext fun g => funext fun j => ?_
    change (fwd (∑ i : Fin d, g i ⊗ₜ[R] Pi.single (M := fun _ : Fin d => R) i (1 : R))) j = g j
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin d,
        (fwd (g i ⊗ₜ[R] Pi.single (M := fun _ : Fin d => R) i (1 : R))) j =
          if j = i then g i else 0 := by
      intro i
      change algebraMap R K (Pi.single (M := fun _ : Fin d => R) i (1 : R) j) * g i = _
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp_rw [hterm]
    simp
  · refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      change bwd (fwd (x + y)) = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
    | tmul c f =>
      change ∑ i : Fin d, (algebraMap R K (f i) * c) ⊗ₜ[R]
          Pi.single (M := fun _ : Fin d => R) i (1 : R) = c ⊗ₜ[R] f
      have hterm : ∀ i : Fin d,
          (algebraMap R K (f i) * c) ⊗ₜ[R] Pi.single (M := fun _ : Fin d => R) i (1 : R) =
            c ⊗ₜ[R] (f i • Pi.single (M := fun _ : Fin d => R) i (1 : R)) := by
        intro i
        rw [← Algebra.smul_def, TensorProduct.smul_tmul]
      simp_rw [hterm, ← TensorProduct.tmul_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply]

private theorem part3_proof : part3_domain_rank_divisibility := by
  intro R P Q _ _ _ _ _ _ d _ ⟨e⟩
  let V := FractionRing R ⊗[R] P
  let W := FractionRing R ⊗[R] Q
  let e_base : (FractionRing R ⊗[R] (P ⊗[R] Q)) ≃ₗ[FractionRing R] (Fin d → FractionRing R) :=
    (TensorProduct.AlgebraTensorModule.congr
      (LinearEquiv.refl (FractionRing R) (FractionRing R)) e).trans
      (tensorFinEquiv R (FractionRing R) d)
  let e_tens : (V ⊗[FractionRing R] W) ≃ₗ[FractionRing R] (Fin d → FractionRing R) :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange R (FractionRing R) P Q).symm.trans e_base
  rw [← Module.finrank_tensorProduct (R := FractionRing R) (S := FractionRing R) (M := V) (M' := W),
    e_tens.finrank_eq]
  simp

/-! ## Part 4: Higher-Rank Invertible-Sheaf Construction `(R × I) ⊗[R] (R × J) ≃ₗ[R] (Fin 4 → R)` -/

private theorem exists_fin_sum_mul
    {R : Type} [CommRing R] {I J : Ideal R} {z : R} (hz : z ∈ I * J) :
    ∃ (m : ℕ) (x : Fin m → ↥I) (y : Fin m → ↥J), z = ∑ k : Fin m, (x k : R) * (y k : R) := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    exact ⟨1, fun _ => ⟨a, ha⟩, fun _ => ⟨b, hb⟩, by simp⟩
  · intro z₁ z₂ h₁ h₂
    rcases h₁ with ⟨m₁, x₁, y₁, rfl⟩
    rcases h₂ with ⟨m₂, x₂, y₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.append_right]

private theorem idealTensorEquivRing
    {R : Type} [CommRing R] (I J : Ideal R) (a : R)
    (hmul : I * J = Ideal.span {a}) (ha : a ∈ nonZeroDivisors R) :
    Nonempty ((↥I ⊗[R] ↥J) ≃ₗ[R] R) := by
  have ha_mem : a ∈ I * J := hmul ▸ Ideal.subset_span rfl
  rcases exists_fin_sum_mul ha_mem with ⟨m, x, y, hsum⟩
  have hcancel : ∀ r s : R, r * a = s * a → r = s := by
    intro r s hrs
    have h0 : (r - s) * a = 0 := by rw [sub_mul, hrs, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ha).2 (r - s) h0)
  have hdiv : ∀ (p : ↥I) (q : ↥J), ∃ r : R, (p : R) * (q : R) = r * a := by
    intro p q
    have hpq : (p : R) * (q : R) ∈ Ideal.span {a} := hmul ▸ Ideal.mul_mem_mul p.2 q.2
    rw [Ideal.mem_span_singleton] at hpq
    rcases hpq with ⟨r, hr⟩
    exact ⟨r, by rw [hr, mul_comm]⟩
  let μ0 : ↥I →ₗ[R] ↥J →ₗ[R] R :=
    { toFun := fun p =>
        { toFun := fun q => Classical.choose (hdiv p q)
          map_add' := fun q₁ q₂ => by
            apply hcancel
            rw [add_mul, ← Classical.choose_spec (hdiv p q₁),
              ← Classical.choose_spec (hdiv p q₂), ← Classical.choose_spec (hdiv p (q₁ + q₂))]
            change (p : R) * ((q₁ : R) + (q₂ : R)) = _
            ring
          map_smul' := fun r q => by
            apply hcancel
            rw [RingHom.id_apply, smul_eq_mul, mul_assoc,
              ← Classical.choose_spec (hdiv p q), ← Classical.choose_spec (hdiv p (r • q))]
            change (p : R) * (r * (q : R)) = _
            ring }
      map_add' := fun p₁ p₂ => by
        ext q
        apply hcancel
        change Classical.choose (hdiv (p₁ + p₂) q) * a =
          (Classical.choose (hdiv p₁ q) + Classical.choose (hdiv p₂ q)) * a
        rw [add_mul, ← Classical.choose_spec (hdiv p₁ q),
          ← Classical.choose_spec (hdiv p₂ q), ← Classical.choose_spec (hdiv (p₁ + p₂) q)]
        change ((p₁ : R) + (p₂ : R)) * (q : R) = _
        ring
      map_smul' := fun r p => by
        ext q
        apply hcancel
        change Classical.choose (hdiv (r • p) q) * a = (r * Classical.choose (hdiv p q)) * a
        rw [mul_assoc, ← Classical.choose_spec (hdiv p q),
          ← Classical.choose_spec (hdiv (r • p) q)]
        change (r * (p : R)) * (q : R) = _
        ring }
  let μ : (↥I ⊗[R] ↥J) →ₗ[R] R := TensorProduct.lift μ0
  let w : ↥I ⊗[R] ↥J := ∑ k : Fin m, x k ⊗ₜ[R] y k
  let σ : R →ₗ[R] (↥I ⊗[R] ↥J) :=
    { toFun := fun r => r • w
      map_add' := fun r₁ r₂ => add_smul r₁ r₂ w
      map_smul' := fun r s => by
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
  refine ⟨LinearEquiv.ofLinearMap μ σ ?_ ?_⟩
  · ext
    change μ ((1 : R) • w) = 1
    rw [one_smul]
    apply hcancel
    rw [one_mul, map_sum, Finset.sum_mul]
    have hterm : ∀ k : Fin m, μ (x k ⊗ₜ[R] y k) * a = (x k : R) * (y k : R) := by
      intro k
      change Classical.choose (hdiv (x k) (y k)) * a = (x k : R) * (y k : R)
      exact (Classical.choose_spec (hdiv (x k) (y k))).symm
    simp_rw [hterm]
    exact hsum.symm
  · apply TensorProduct.ext'
    intro p q
    change (μ (p ⊗ₜ[R] q)) • w = p ⊗ₜ[R] q
    set r : R := Classical.choose (hdiv p q)
    have hr : (p : R) * (q : R) = r * a := Classical.choose_spec (hdiv p q)
    have hp_decomp : p = ∑ k : Fin m, (Classical.choose (hdiv p (y k))) • x k := by
      ext
      apply hcancel
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
      have h1 : ∀ k : Fin m,
          ((Classical.choose (hdiv p (y k)) • x k : ↥I) : R) * a =
            (p : R) * ((x k : R) * (y k : R)) := by
        intro k
        change (Classical.choose (hdiv p (y k)) * (x k : R)) * a = _
        calc (Classical.choose (hdiv p (y k)) * (x k : R)) * a
            = (Classical.choose (hdiv p (y k)) * a) * (x k : R) := by ring
          _ = ((p : R) * (y k : R)) * (x k : R) := by
                rw [← Classical.choose_spec (hdiv p (y k))]
          _ = (p : R) * ((x k : R) * (y k : R)) := by ring
      simp_rw [h1, ← Finset.mul_sum, ← hsum]
    have hq_rel : ∀ k : Fin m, (Classical.choose (hdiv p (y k))) • q = r • y k := by
      intro k
      ext
      apply hcancel
      change (Classical.choose (hdiv p (y k)) * (q : R)) * a = (r * (y k : R)) * a
      calc (Classical.choose (hdiv p (y k)) * (q : R)) * a
          = (Classical.choose (hdiv p (y k)) * a) * (q : R) := by ring
        _ = ((p : R) * (y k : R)) * (q : R) := by
              rw [← Classical.choose_spec (hdiv p (y k))]
        _ = ((p : R) * (q : R)) * (y k : R) := by ring
        _ = (r * a) * (y k : R) := by rw [hr]
        _ = (r * (y k : R)) * a := by ring
    calc r • w
        = ∑ k : Fin m, r • (x k ⊗ₜ[R] y k) := Finset.smul_sum
      _ = ∑ k : Fin m, x k ⊗ₜ[R] (r • y k) := by
            refine Finset.sum_congr rfl fun k _ => (TensorProduct.tmul_smul r (x k) (y k)).symm
      _ = ∑ k : Fin m, x k ⊗ₜ[R] ((Classical.choose (hdiv p (y k))) • q) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hq_rel k]
      _ = ∑ k : Fin m, ((Classical.choose (hdiv p (y k))) • x k) ⊗ₜ[R] q := by
            refine Finset.sum_congr rfl fun k _ => (TensorProduct.smul_tmul _ (x k) q).symm
      _ = (∑ k : Fin m, (Classical.choose (hdiv p (y k))) • x k) ⊗ₜ[R] q :=
            (TensorProduct.sum_tmul _ _ q).symm
      _ = p ⊗ₜ[R] q := by rw [← hp_decomp]

private theorem comaximalProdEquiv
    {R : Type} [CommRing R] (I J : Ideal R) (a : R)
    (hcop : I ⊔ J = ⊤) (hmul : I * J = Ideal.span {a}) (ha : a ∈ nonZeroDivisors R) :
    Nonempty ((↥I × ↥J) ≃ₗ[R] (R × R)) := by
  have h1 : (1 : R) ∈ I ⊔ J := hcop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨u, hu, v, hv, huv⟩
  have hcancel : ∀ r s : R, r * a = s * a → r = s := by
    intro r s hrs
    have h0 : (r - s) * a = 0 := by rw [sub_mul, hrs, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ha).2 (r - s) h0)
  have hdiv : ∀ (p : ↥I) (q : ↥J), ∃ r : R, v * (p : R) - u * (q : R) = r * a := by
    intro p q
    have hmem : v * (p : R) - u * (q : R) ∈ Ideal.span {a} := by
      rw [← hmul]
      have hvp : v * (p : R) ∈ I * J :=
        mul_comm (p : R) v ▸ Ideal.mul_mem_mul p.2 hv
      have huq : u * (q : R) ∈ I * J := Ideal.mul_mem_mul hu q.2
      exact (I * J).sub_mem hvp huq
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    exact ⟨r, by rw [hr, mul_comm]⟩
  have ha_in_IJ : a ∈ I * J := hmul ▸ Ideal.subset_span rfl
  have ha_in_I : a ∈ I := Ideal.mul_le_left ha_in_IJ
  have ha_in_J : a ∈ J := Ideal.mul_le_right ha_in_IJ
  let dval : ↥I → ↥J → R := fun p q => Classical.choose (hdiv p q)
  have hdval : ∀ (p : ↥I) (q : ↥J), v * (p : R) - u * (q : R) = dval p q * a :=
    fun p q => Classical.choose_spec (hdiv p q)
  let mkI : R → R → ↥I := fun r s =>
    ⟨r * u + s * a, I.add_mem (I.mul_mem_left r hu) (I.mul_mem_left s ha_in_I)⟩
  let mkJ : R → R → ↥J := fun r s =>
    ⟨r * v - s * a, J.sub_mem (J.mul_mem_left r hv) (J.mul_mem_left s ha_in_J)⟩
  refine ⟨{
    toFun := fun pq => ((pq.1 : R) + (pq.2 : R), dval pq.1 pq.2)
    invFun := fun rs => (mkI rs.1 rs.2, mkJ rs.1 rs.2)
    map_add' := fun x y => Prod.ext
      (by show (x.1 : R) + (y.1 : R) + ((x.2 : R) + (y.2 : R)) =
            (x.1 : R) + (x.2 : R) + ((y.1 : R) + (y.2 : R)); ring)
      (hcancel _ _ (by
        change dval (x.1 + y.1) (x.2 + y.2) * a = (dval x.1 x.2 + dval y.1 y.2) * a
        rw [add_mul, ← hdval x.1 x.2, ← hdval y.1 y.2, ← hdval (x.1 + y.1) (x.2 + y.2)]
        show v * ((x.1 : R) + (y.1 : R)) - u * ((x.2 : R) + (y.2 : R)) = _
        ring))
    map_smul' := fun r x => Prod.ext
      (by show r * (x.1 : R) + r * (x.2 : R) = r * ((x.1 : R) + (x.2 : R)); ring)
      (hcancel _ _ (by
        change dval (r • x.1) (r • x.2) * a = (r * dval x.1 x.2) * a
        rw [mul_assoc, ← hdval x.1 x.2, ← hdval (r • x.1) (r • x.2)]
        show v * (r * (x.1 : R)) - u * (r * (x.2 : R)) = _
        ring))
    left_inv := fun ⟨p, q⟩ => Prod.ext
      (Subtype.ext (by
        show ((p : R) + (q : R)) * u + dval p q * a = (p : R)
        rw [← hdval p q]
        calc ((p : R) + (q : R)) * u + (v * (p : R) - u * (q : R)) = (u + v) * (p : R) := by ring
          _ = 1 * (p : R) := by rw [huv]
          _ = (p : R) := one_mul _))
      (Subtype.ext (by
        show ((p : R) + (q : R)) * v - dval p q * a = (q : R)
        rw [← hdval p q]
        calc ((p : R) + (q : R)) * v - (v * (p : R) - u * (q : R)) = (u + v) * (q : R) := by ring
          _ = 1 * (q : R) := by rw [huv]
          _ = (q : R) := one_mul _))
    right_inv := fun ⟨r, s⟩ => Prod.ext
      (by
        show (r * u + s * a) + (r * v - s * a) = r
        calc (r * u + s * a) + (r * v - s * a) = r * (u + v) := by ring
          _ = r * 1 := by rw [huv]
          _ = r := mul_one r)
      (hcancel _ _ (by
        rw [← hdval (mkI r s) (mkJ r s)]
        show v * (r * u + s * a) - u * (r * v - s * a) = s * a
        calc v * (r * u + s * a) - u * (r * v - s * a) = (u + v) * (s * a) := by ring
          _ = 1 * (s * a) := by rw [huv]
          _ = s * a := one_mul _)) }⟩

private theorem part4_proof : part4_higher_rank_comaximal_invertible := by
  intro R _ I J a hcop hmul ha
  rcases idealTensorEquivRing I J a hmul ha with ⟨eIJ⟩
  rcases comaximalProdEquiv I J a hcop hmul ha with ⟨eProd⟩
  let e1 : ((R × ↥I) ⊗[R] (R × ↥J)) ≃ₗ[R]
      ((R ⊗[R] (R × ↥J)) × (↥I ⊗[R] (R × ↥J))) :=
    TensorProduct.prodLeft R R R ↥I (R × ↥J)
  let e2 : ((R ⊗[R] (R × ↥J)) × (↥I ⊗[R] (R × ↥J))) ≃ₗ[R]
      ((R × ↥J) × ((↥I ⊗[R] R) × (↥I ⊗[R] ↥J))) :=
    LinearEquiv.prodCongr (TensorProduct.lid R (R × ↥J))
      (TensorProduct.prodRight R R ↥I R ↥J)
  let e3 : ((R × ↥J) × ((↥I ⊗[R] R) × (↥I ⊗[R] ↥J))) ≃ₗ[R]
      ((R × ↥J) × (↥I × R)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R (R × ↥J))
      (LinearEquiv.prodCongr (TensorProduct.rid R ↥I) eIJ)
  let e4 : ((R × ↥J) × (↥I × R)) ≃ₗ[R] ((R × R) × (↥I × ↥J)) :=
    { toFun := fun x => ((x.1.1, x.2.2), (x.2.1, x.1.2))
      invFun := fun y => ((y.1.1, y.2.2), (y.2.1, y.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e5 : ((R × R) × (↥I × ↥J)) ≃ₗ[R] ((R × R) × (R × R)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R (R × R)) eProd
  let e6 : ((R × R) × (R × R)) ≃ₗ[R] (Fin 4 → R) :=
    { toFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x.1.1
        | ⟨1, _⟩ => x.1.2
        | ⟨2, _⟩ => x.2.1
        | ⟨3, _⟩ => x.2.2
      invFun := fun f => ((f 0, f 1), (f 2, f 3))
      left_inv := fun _ => rfl
      right_inv := fun f => by
        ext i
        fin_cases i <;> rfl
      map_add' := fun x y => by
        ext i
        fin_cases i <;> rfl
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> rfl }
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))⟩

end OMA.P_mo_329982

theorem OMA.solution : type_of% @OMA.S_mo_329982.main :=
  ⟨OMA.P_mo_329982.part1_proof,
   OMA.P_mo_329982.part2_proof,
   OMA.P_mo_329982.part3_proof,
   OMA.P_mo_329982.part4_proof⟩
