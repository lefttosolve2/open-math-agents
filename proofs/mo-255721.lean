import OMAStatements.S_mo_255721

namespace OMA.S_mo_255721

section Proofs

/-! ### Part 3: Jacobson Density Theorem -/

private theorem jacobson_annihilator_sep {k D V : Type} [Field k] [Ring D] [Algebra k D]
    [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]
    (hSimple : IsSimpleModule D V)
    (hEnd : ∀ Φ : V →ₗ[D] V, ∃ c : k, ∀ v : V, Φ v = c • v) :
    ∀ (m : ℕ) (v : Fin (m + 1) → V), LinearIndependent k v →
      ∃ d : D, (∀ i : Fin m, d • v i.castSucc = 0) ∧ d • v (Fin.last m) ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro v hv
    refine ⟨1, fun i => Fin.elim0 i, ?_⟩
    rw [one_smul]
    exact hv.ne_zero 0
  | succ m' ih =>
    intro v hv
    let I : Submodule D D :=
      { carrier := { d : D | ∀ i : Fin m', d • v i.castSucc.castSucc = 0 }
        add_mem' := fun {a b} ha hb i => by rw [add_smul, ha i, hb i, add_zero]
        zero_mem' := fun i => by rw [zero_smul]
        smul_mem' := fun r {a} ha i => by
          change (r * a) • v i.castSucc.castSucc = 0
          rw [mul_smul, ha i, smul_zero] }
    let u : V := v (Fin.last m').castSucc
    let z : V := v (Fin.last (m' + 1))
    let v₁ : Fin (m' + 1) → V := fun i => v i.castSucc
    have hv₁ : LinearIndependent k v₁ :=
      hv.comp Fin.castSucc (Fin.castSucc_injective (m' + 1))
    rcases ih v₁ hv₁ with ⟨d₀, hd₀_zero, hd₀_ne⟩
    have hd₀_mem : d₀ ∈ I := hd₀_zero
    let Iu : Submodule D V :=
      { carrier := { x : V | ∃ d ∈ I, d • u = x }
        add_mem' := by
          rintro _ _ ⟨d₁, h1, rfl⟩ ⟨d₂, h2, rfl⟩
          exact ⟨d₁ + d₂, I.add_mem h1 h2, add_smul d₁ d₂ u⟩
        zero_mem' := ⟨0, I.zero_mem, zero_smul D u⟩
        smul_mem' := by
          rintro r _ ⟨d, hd, rfl⟩
          exact ⟨r * d, I.smul_mem r hd, mul_smul r d u⟩ }
    have hIu_ne : Iu ≠ ⊥ := by
      intro hbot
      have hmem : d₀ • u ∈ Iu := ⟨d₀, hd₀_mem, rfl⟩
      rw [hbot] at hmem
      exact hd₀_ne hmem
    have hIu_top : Iu = ⊤ := (hSimple.eq_bot_or_eq_top Iu).resolve_left hIu_ne
    by_contra hno
    push Not at hno
    have hkill : ∀ d ∈ I, d • u = 0 → d • z = 0 := by
      intro d hd hdu
      apply hno d
      intro i
      refine Fin.lastCases ?_ (fun j => hd j) i
      exact hdu
    have hsurj : ∀ x : V, ∃ d ∈ I, d • u = x := fun x => by
      have : x ∈ Iu := by rw [hIu_top]; trivial
      exact this
    let pick (x : V) : D := (hsurj x).choose
    have hpick_mem (x : V) : pick x ∈ I := (hsurj x).choose_spec.1
    have hpick_eq (x : V) : pick x • u = x := (hsurj x).choose_spec.2
    have hwd : ∀ (d₁ d₂ : D), d₁ ∈ I → d₂ ∈ I → d₁ • u = d₂ • u → d₁ • z = d₂ • z := by
      intro d₁ d₂ h1 h2 heq
      have hsub : (d₁ - d₂) • z = 0 :=
        hkill (d₁ - d₂) (I.sub_mem h1 h2) (by rw [sub_smul, heq, sub_self])
      rw [sub_smul, sub_eq_zero] at hsub
      exact hsub
    let Φ : V →ₗ[D] V :=
      { toFun := fun x => pick x • z
        map_add' := fun x y => by
          have h1 : pick (x + y) • u = (pick x + pick y) • u := by
            rw [hpick_eq, add_smul, hpick_eq, hpick_eq]
          rw [hwd _ _ (hpick_mem (x + y)) (I.add_mem (hpick_mem x) (hpick_mem y)) h1, add_smul]
        map_smul' := fun r x => by
          dsimp
          have h1 : pick (r • x) • u = (r * pick x) • u := by
            rw [hpick_eq, mul_smul, hpick_eq]
          rw [hwd _ _ (hpick_mem (r • x)) (I.smul_mem r (hpick_mem x)) h1]
          change (r * pick x) • z = r • (pick x • z)
          exact mul_smul r (pick x) z }
    rcases hEnd Φ with ⟨c, hc⟩
    have hI_ann : ∀ d ∈ I, d • (z - c • u) = 0 := by
      intro d hd
      have hΦd : Φ (d • u) = d • z :=
        hwd (pick (d • u)) d (hpick_mem (d • u)) hd (hpick_eq (d • u))
      have hcz : d • z = c • (d • u) := by rw [← hΦd, hc]
      rw [smul_sub, hcz, smul_algebra_smul_comm, sub_self]
    let v₂ : Fin (m' + 1) → V :=
      Fin.snoc (fun i : Fin m' => v i.castSucc.castSucc) (z - c • u)
    have hv₂ : LinearIndependent k v₂ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : ∑ i : Fin m', g i.castSucc • v i.castSucc.castSucc +
          g (Fin.last m') • (z - c • u) = 0 := by
        simpa [v₂, Fin.sum_univ_castSucc] using hg
      let g' : Fin (m' + 2) → k :=
        Fin.snoc (Fin.snoc (fun i : Fin m' => g i.castSucc) (- (g (Fin.last m') * c)))
          (g (Fin.last m'))
      have hsum' : ∑ i : Fin (m' + 2), g' i • v i = 0 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [g', Fin.snoc_last, Fin.snoc_castSucc]
        change ∑ i : Fin m', g i.castSucc • v i.castSucc.castSucc +
            (-(g (Fin.last m') * c)) • u + g (Fin.last m') • z = 0
        have heq : ∑ i : Fin m', g i.castSucc • v i.castSucc.castSucc +
            (-(g (Fin.last m') * c)) • u + g (Fin.last m') • z =
            ∑ i : Fin m', g i.castSucc • v i.castSucc.castSucc +
            g (Fin.last m') • (z - c • u) := by
          rw [smul_sub, neg_smul, mul_smul]
          abel
        rw [heq, hsum]
      have hg'0 := Fintype.linearIndependent_iff.mp hv g' hsum'
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [g'] using hg'0 (Fin.last (m' + 1))
      · simpa [g'] using hg'0 j.castSucc.castSucc
    rcases ih v₂ hv₂ with ⟨d, hd_zero, hd_ne⟩
    have hd_mem : d ∈ I := fun i => by simpa [v₂] using hd_zero i
    have hd_last : d • (z - c • u) ≠ 0 := by simpa [v₂] using hd_ne
    exact hd_last (hI_ann d hd_mem)

private theorem jacobson_density_fin {k D V : Type} [Field k] [Ring D] [Algebra k D]
    [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]
    (hSimple : IsSimpleModule D V)
    (hEnd : ∀ Φ : V →ₗ[D] V, ∃ c : k, ∀ v : V, Φ v = c • v)
    (n : ℕ) (v : Fin n → V) (hv : LinearIndependent k v) (w : Fin n → V) :
    ∃ d : D, ∀ i : Fin n, d • v i = w i := by
  cases n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ m =>
    have hex : ∀ j : Fin (m + 1), ∃ d : D, (∀ i, i ≠ j → d • v i = 0) ∧ d • v j = w j := by
      intro j
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
      have hvσ : LinearIndependent k (v ∘ σ) := hv.comp σ σ.injective
      rcases jacobson_annihilator_sep hSimple hEnd m (v ∘ σ) hvσ with ⟨d₁, hd₁_zero, hd₁_ne⟩
      have hd₁_j : d₁ • v j ≠ 0 := by
        simpa [σ, Equiv.swap_apply_right] using hd₁_ne
      have hd₁_other : ∀ i, i ≠ j → d₁ • v i = 0 := by
        intro i hij
        have hne : σ.symm i ≠ Fin.last m := by
          intro h
          apply hij
          have := congrArg σ h
          simpa [σ, Equiv.swap_apply_right] using this
        obtain ⟨k₀, hk₀⟩ := Fin.exists_castSucc_eq.mpr hne
        have h := hd₁_zero k₀
        rw [hk₀] at h
        simpa [Function.comp] using h
      let S : Submodule D V := Submodule.span D {d₁ • v j}
      have hS_ne : S ≠ ⊥ := by
        intro hbot
        have hmem : d₁ • v j ∈ S := Submodule.subset_span rfl
        rw [hbot] at hmem
        exact hd₁_j hmem
      have hS_top : S = ⊤ := (hSimple.eq_bot_or_eq_top S).resolve_left hS_ne
      have hw_mem : w j ∈ S := by rw [hS_top]; trivial
      rw [Submodule.mem_span_singleton] at hw_mem
      rcases hw_mem with ⟨r, hr⟩
      refine ⟨r * d₁, fun i hij => ?_, ?_⟩
      · rw [mul_smul, hd₁_other i hij, smul_zero]
      · rw [mul_smul, hr]
    choose d hd_other hd_self using hex
    refine ⟨∑ j : Fin (m + 1), d j, fun i => ?_⟩
    rw [Finset.sum_smul, Finset.sum_eq_single i]
    · exact hd_self i
    · intro j _ hji
      exact hd_other j i (Ne.symm hji)
    · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem part3_jacobson_density (k D V : Type) [Field k] [Ring D] [Algebra k D]
    [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]
    (hSimple : IsSimpleModule D V)
    (hEnd : ∀ Φ : V →ₗ[D] V, ∃ c : k, ∀ v : V, Φ v = c • v)
    (M : Submodule k V) [Module.Finite k M] (L : M →ₗ[k] V) :
    ∃ d : D, ∀ m : M, d • m.1 = L m := by
  let b := Module.finBasis k M
  let v : Fin (Module.finrank k M) → V := fun i => (b i).1
  have hv : LinearIndependent k v :=
    b.linearIndependent.map' M.subtype M.ker_subtype
  rcases jacobson_density_fin hSimple hEnd (Module.finrank k M) v hv (fun i => L (b i))
    with ⟨d, hd⟩
  refine ⟨d, fun m => ?_⟩
  have hm : m = ∑ i, b.repr m i • b i := (b.sum_repr m).symm
  conv_lhs => rw [hm]
  conv_rhs => rw [hm]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.smul_sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_algebra_smul_comm]
  exact congrArg (b.repr m i • ·) (hd i)

/-! ### General Properties of Grothendieck Differential Operators -/

private theorem diffOpCommutator_zero {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q] (a : A) :
    diffOpCommutator k A a (0 : P →ₗ[k] Q) = 0 :=
  LinearMap.ext fun p => by simp [diffOpCommutator]

private theorem diffOpCommutator_add {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    (a : A) (T₁ T₂ : P →ₗ[k] Q) :
    diffOpCommutator k A a (T₁ + T₂) =
      diffOpCommutator k A a T₁ + diffOpCommutator k A a T₂ :=
  LinearMap.ext fun p => by simp [diffOpCommutator, smul_add]; abel

private theorem diffOpCommutator_smul {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    (a : A) (c : k) (T : P →ₗ[k] Q) :
    diffOpCommutator k A a (c • T) = c • diffOpCommutator k A a T :=
  LinearMap.ext fun p => by simp [diffOpCommutator, smul_algebra_smul_comm, smul_sub]

private theorem diffOpCommutator_neg {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    (a : A) (T : P →ₗ[k] Q) :
    diffOpCommutator k A a (-T) = -diffOpCommutator k A a T :=
  LinearMap.ext fun p => by simp [diffOpCommutator, sub_eq_add_neg, add_comm]

private theorem diffOpCommutator_sub {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    (a : A) (T₁ T₂ : P →ₗ[k] Q) :
    diffOpCommutator k A a (T₁ - T₂) =
      diffOpCommutator k A a T₁ - diffOpCommutator k A a T₂ := by
  rw [sub_eq_add_neg, diffOpCommutator_add, diffOpCommutator_neg, ← sub_eq_add_neg]

private theorem diffOpCommutator_comp {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q R : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    [AddCommGroup R] [Module k R] [Module A R] [IsScalarTower k A R]
    (a : A) (T : Q →ₗ[k] R) (S : P →ₗ[k] Q) :
    diffOpCommutator k A a (T.comp S) =
      T.comp (diffOpCommutator k A a S) + (diffOpCommutator k A a T).comp S :=
  LinearMap.ext fun p => by simp [diffOpCommutator, map_sub]

private theorem isDiffOp_zero_op {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q] (n : ℕ) :
    IsDiffOp k A n (0 : P →ₗ[k] Q) := by
  induction n with
  | zero => intro a p; simp
  | succ n ih => intro a; rw [diffOpCommutator_zero]; exact ih

private theorem isDiffOp_add {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    {n : ℕ} {T₁ T₂ : P →ₗ[k] Q} (h₁ : IsDiffOp k A n T₁) (h₂ : IsDiffOp k A n T₂) :
    IsDiffOp k A n (T₁ + T₂) := by
  induction n generalizing T₁ T₂ with
  | zero => intro a p; simp [h₁ a p, h₂ a p, smul_add]
  | succ n ih =>
    intro a; rw [diffOpCommutator_add]; exact ih (h₁ a) (h₂ a)

private theorem isDiffOp_smul {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    {n : ℕ} {T : P →ₗ[k] Q} (c : k) (h : IsDiffOp k A n T) :
    IsDiffOp k A n (c • T) := by
  induction n generalizing T with
  | zero => intro a p; simp [h a p, smul_algebra_smul_comm]
  | succ n ih => intro a; rw [diffOpCommutator_smul]; exact ih (h a)

private theorem isDiffOp_neg {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    {n : ℕ} {T : P →ₗ[k] Q} (h : IsDiffOp k A n T) :
    IsDiffOp k A n (-T) := by
  simpa using isDiffOp_smul (-1 : k) h

private theorem isDiffOp_sub {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    {n : ℕ} {T₁ T₂ : P →ₗ[k] Q} (h₁ : IsDiffOp k A n T₁) (h₂ : IsDiffOp k A n T₂) :
    IsDiffOp k A n (T₁ - T₂) := by
  rw [sub_eq_add_neg]; exact isDiffOp_add h₁ (isDiffOp_neg h₂)

private theorem isDiffOp_succ {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    {n : ℕ} {T : P →ₗ[k] Q} (h : IsDiffOp k A n T) :
    IsDiffOp k A (n + 1) T := by
  induction n generalizing T with
  | zero =>
    intro a b p
    have h0 : diffOpCommutator k A a T = 0 :=
      LinearMap.ext fun q => by simp [diffOpCommutator, h a q]
    rw [h0]; simp
  | succ n ih =>
    intro a; exact ih (h a)

private theorem isDiffOp_mono {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    {n m : ℕ} (hnm : n ≤ m) {T : P →ₗ[k] Q} (h : IsDiffOp k A n T) :
    IsDiffOp k A m T := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact isDiffOp_succ ih

private theorem isDiffOp_comp {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q R : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    [AddCommGroup R] [Module k R] [Module A R] [IsScalarTower k A R]
    {n m : ℕ} {T : Q →ₗ[k] R} {S : P →ₗ[k] Q}
    (hT : IsDiffOp k A n T) (hS : IsDiffOp k A m S) :
    IsDiffOp k A (n + m) (T.comp S) := by
  suffices ∀ s n m (T : Q →ₗ[k] R) (S : P →ₗ[k] Q),
      n + m = s → IsDiffOp k A n T → IsDiffOp k A m S → IsDiffOp k A s (T.comp S) from
    this (n + m) n m T S rfl hT hS
  intro s
  induction s with
  | zero =>
    intro n m T S hnm hT hS
    have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst hn; subst hm
    intro a p
    simp [hS a p, hT a (S p)]
  | succ s ih =>
    intro n m T S hnm hT hS a
    rw [diffOpCommutator_comp]
    apply isDiffOp_add
    · cases m with
      | zero =>
        have h0 : diffOpCommutator k A a S = 0 :=
          LinearMap.ext fun p => by simp [diffOpCommutator, hS a p]
        rw [h0, LinearMap.comp_zero]
        exact isDiffOp_zero_op s
      | succ m' =>
        exact ih n m' T (diffOpCommutator k A a S) (by omega) hT (hS a)
    · cases n with
      | zero =>
        have h0 : diffOpCommutator k A a T = 0 :=
          LinearMap.ext fun q => by simp [diffOpCommutator, hT a q]
        rw [h0, LinearMap.zero_comp]
        exact isDiffOp_zero_op s
      | succ n' =>
        exact ih n' m (diffOpCommutator k A a T) S (by omega) (hT a) hS

private theorem isDiffOp_id {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P] :
    IsDiffOp k A 0 (LinearMap.id : P →ₗ[k] P) := by
  intro a p; rfl

private theorem isDiffOp_derivation {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (δ : Derivation k A A) : IsDiffOp k A 1 δ.toLinearMap := by
  intro a b f
  simp only [diffOpCommutator, LinearMap.coe_mk, AddHom.coe_mk, Derivation.coeFn_coe,
    smul_eq_mul, Derivation.leibniz]
  ring

private theorem isDiffOp_pow {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    {d : ℕ} {T : P →ₗ[k] P} (hT : IsDiffOp k A d T) (j : ℕ) :
    IsDiffOp k A (j * d) (T ^ j) := by
  induction j with
  | zero =>
    simpa [Module.End.one_eq_id] using (isDiffOp_id (k := k) (A := A) (P := P))
  | succ j ih =>
    rw [pow_succ', Module.End.mul_eq_comp]
    have h := isDiffOp_comp hT ih
    simpa [Nat.succ_mul, Nat.add_comm] using h

private theorem isDiffOp_finset_sum {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {P Q : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → (P →ₗ[k] Q))
    (hf : ∀ i ∈ s, IsDiffOp k A n (f i)) :
    IsDiffOp k A n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isDiffOp_zero_op (k := k) (A := A) (P := P) (Q := Q) n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDiffOp_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private def diffOpSubalgebra (k A P : Type) [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P] :
    Subalgebra k (Module.End k P) where
  carrier := { T | ∃ n, IsDiffOp k A n T }
  mul_mem' := by
    rintro T S ⟨n, hT⟩ ⟨m, hS⟩
    exact ⟨n + m, isDiffOp_comp hT hS⟩
  one_mem' := ⟨0, isDiffOp_id⟩
  add_mem' := by
    rintro T S ⟨n, hT⟩ ⟨m, hS⟩
    exact ⟨max n m, isDiffOp_add (isDiffOp_mono (le_max_left n m) hT)
      (isDiffOp_mono (le_max_right n m) hS)⟩
  zero_mem' := ⟨0, isDiffOp_zero_op 0⟩
  algebraMap_mem' c := ⟨0, isDiffOp_smul c isDiffOp_id⟩

/-! ### Part 1: Affine Density on `A = MvPolynomial (Fin r) k` -/

private theorem pderiv_pow_monomial {k : Type} [Field k] {r : ℕ} (i : Fin r) (e : ℕ)
    (s : Fin r →₀ ℕ) :
    ((MvPolynomial.pderiv i).toLinearMap ^ e) (MvPolynomial.monomial s (1 : k)) =
      if e ≤ s i then
        ((Nat.descFactorial (s i) e : ℕ) : k) •
          MvPolynomial.monomial (s - Finsupp.single i e) (1 : k)
      else 0 := by
  induction e generalizing s with
  | zero => simp [Module.End.one_eq_id]
  | succ e ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih]
    by_cases hle : e ≤ s i
    · rw [if_pos hle, map_smul]
      change ((Nat.descFactorial (s i) e : ℕ) : k) •
        MvPolynomial.pderiv i (MvPolynomial.monomial (s - Finsupp.single i e) (1 : k)) = _
      rw [MvPolynomial.pderiv_monomial]
      have hsub_i : (s - Finsupp.single i e) i = s i - e := by simp
      by_cases hle' : e + 1 ≤ s i
      · rw [if_pos hle', hsub_i]
        have heq_s : s - Finsupp.single i e - Finsupp.single i 1 =
            s - Finsupp.single i (e + 1) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp; omega
          · simp [Finsupp.tsub_apply, hji]
        rw [heq_s, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial,
          smul_eq_mul, smul_eq_mul, one_mul, mul_one]
        congr 1
        rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
      · rw [if_neg hle', hsub_i]
        have h0 : s i - e = 0 := by omega
        rw [h0, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero, smul_zero]
    · rw [if_neg hle, map_zero]
      have hle' : ¬ (e + 1 ≤ s i) := by omega
      rw [if_neg hle']

private noncomputable def pderivList {k : Type} [Field k] {r : ℕ} (s : Fin r →₀ ℕ) :
    List (Fin r) → (MvPolynomial (Fin r) k →ₗ[k] MvPolynomial (Fin r) k)
  | [] => LinearMap.id
  | a :: l => ((MvPolynomial.pderiv a).toLinearMap ^ (s a)).comp (pderivList s l)

private theorem pderivList_isDiffOp {k : Type} [Field k] {r : ℕ} (s : Fin r →₀ ℕ)
    (l : List (Fin r)) :
    ∃ n : ℕ, IsDiffOp k (MvPolynomial (Fin r) k) n (pderivList s l) := by
  induction l with
  | nil => exact ⟨0, isDiffOp_id⟩
  | cons a l ih =>
    rcases ih with ⟨n, hn⟩
    have ha : IsDiffOp k (MvPolynomial (Fin r) k) (s a * 1)
        ((MvPolynomial.pderiv a).toLinearMap ^ (s a)) :=
      isDiffOp_pow (isDiffOp_derivation (MvPolynomial.pderiv a)) (s a)
    exact ⟨s a * 1 + n, isDiffOp_comp ha hn⟩

private theorem pderivList_on_monomial {k : Type} [Field k] {r : ℕ} (s : Fin r →₀ ℕ) :
    ∀ (l : List (Fin r)), l.Nodup → ∀ (t : Fin r →₀ ℕ),
      pderivList s l (MvPolynomial.monomial t (1 : k)) =
        if ∀ j ∈ l, s j ≤ t j then
          (∏ j ∈ l.toFinset, ((Nat.descFactorial (t j) (s j) : ℕ) : k)) •
            MvPolynomial.monomial (t - ∑ j ∈ l.toFinset, Finsupp.single j (s j)) (1 : k)
        else 0 := by
  intro l
  induction l with
  | nil =>
    intro _ t
    simp [pderivList]
  | cons a l ih =>
    intro hnd t
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha, hnd_l⟩
    simp only [pderivList, LinearMap.comp_apply, ih hnd_l t]
    by_cases hl : ∀ j ∈ l, s j ≤ t j
    · rw [if_pos hl, map_smul, pderiv_pow_monomial]
      have ha_not_fin : a ∉ l.toFinset := by simpa using ha
      have ha_val : (t - ∑ j ∈ l.toFinset, Finsupp.single j (s j)) a = t a := by
        rw [Finsupp.tsub_apply]
        have h0 : (∑ j ∈ l.toFinset, Finsupp.single j (s j)) a = 0 := by
          rw [Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun j hj =>
            Finsupp.single_eq_of_ne (fun h => ha_not_fin (h ▸ hj))
        rw [h0, Nat.sub_zero]
      rw [ha_val]
      by_cases hsa : s a ≤ t a
      · have hall : ∀ j ∈ a :: l, s j ≤ t j := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hjl
          · exact hsa
          · exact hl j hjl
        rw [if_pos hsa, if_pos hall, smul_smul, List.toFinset_cons,
          Finset.prod_insert ha_not_fin, Finset.sum_insert ha_not_fin,
          tsub_add_eq_tsub_tsub_swap, mul_comm]
      · have hnot : ¬ ∀ j ∈ a :: l, s j ≤ t j := fun h => hsa (h a (List.mem_cons_self ..))
        rw [if_neg hsa, if_neg hnot, smul_zero]
    · have hnot : ¬ ∀ j ∈ a :: l, s j ≤ t j := fun h => hl (fun j hj => h j (List.mem_cons_of_mem a hj))
      rw [if_neg hl, map_zero, if_neg hnot]

private theorem mvPoly_exists_diffOp_to_one {k : Type} [Field k] [CharZero k] {r : ℕ}
    (f : MvPolynomial (Fin r) k) (hf : f ≠ 0) :
    ∃ (T : MvPolynomial (Fin r) k →ₗ[k] MvPolynomial (Fin r) k) (n : ℕ),
      IsDiffOp k (MvPolynomial (Fin r) k) n T ∧ T f = 1 := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨s, hs_mem, hs_max⟩ :=
    Finset.exists_max_image f.support (fun t : Fin r →₀ ℕ => ∑ j : Fin r, t j) hne
  let P : MvPolynomial (Fin r) k →ₗ[k] MvPolynomial (Fin r) k := pderivList s (List.finRange r)
  have hfin : (List.finRange r).toFinset = Finset.univ := by
    ext j; simp
  have hPf : P f = MvPolynomial.C (f.coeff s * ∏ j : Fin r, ((s j).factorial : k)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, Finset.sum_eq_single s]
    · have hmon : MvPolynomial.monomial s (f.coeff s) =
          f.coeff s • MvPolynomial.monomial s (1 : k) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, map_smul, pderivList_on_monomial s (List.finRange r) (List.nodup_finRange r) s]
      rw [if_pos (fun _ _ => le_rfl), hfin]
      have hsub : s - ∑ j : Fin r, Finsupp.single j (s j) = 0 := by
        ext i; simp
      rw [hsub]
      simp only [Nat.descFactorial_self, MvPolynomial.monomial_zero',
        MvPolynomial.smul_eq_C_mul, map_one, mul_one, ← map_mul]
    · intro t ht hts
      have hmon : MvPolynomial.monomial t (f.coeff t) =
          f.coeff t • MvPolynomial.monomial t (1 : k) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, map_smul, pderivList_on_monomial s (List.finRange r) (List.nodup_finRange r) t]
      have hnot : ¬ ∀ j ∈ List.finRange r, s j ≤ t j := by
        intro hall
        have hall' : ∀ j : Fin r, s j ≤ t j := fun j => hall j (List.mem_finRange j)
        have hle : ∑ j : Fin r, t j ≤ ∑ j : Fin r, s j := hs_max t ht
        have heq_sum : ∑ j : Fin r, s j = ∑ j : Fin r, t j :=
          le_antisymm (Finset.sum_le_sum fun j _ => hall' j) hle
        have hpt : ∀ j : Fin r, s j = t j := fun j =>
          (Finset.sum_eq_sum_iff_of_le (fun i _ => hall' i)).mp heq_sum j (Finset.mem_univ j)
        exact hts (Finsupp.ext fun j => (hpt j).symm)
      rw [if_neg hnot, smul_zero]
    · intro hs; exact absurd hs_mem hs
  have hc_ne : f.coeff s * ∏ j : Fin r, ((s j).factorial : k) ≠ 0 := by
    apply mul_ne_zero
    · exact MvPolynomial.mem_support_iff.mp hs_mem
    · rw [Finset.prod_ne_zero_iff]
      intro j _
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s j))
  rcases pderivList_isDiffOp (k := k) s (List.finRange r) with ⟨n, hn⟩
  let c : k := (f.coeff s * ∏ j : Fin r, ((s j).factorial : k))⁻¹
  refine ⟨c • P, n, isDiffOp_smul c hn, ?_⟩
  rw [LinearMap.smul_apply, hPf, MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]

private theorem mvPoly_pderiv_eq_zero_imp_const {k : Type} [Field k] [CharZero k] {r : ℕ}
    (f : MvPolynomial (Fin r) k) (h : ∀ i : Fin r, MvPolynomial.pderiv i f = 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  ext s
  rw [MvPolynomial.coeff_C]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [if_neg (Ne.symm hs)]
    have hex : ∃ i : Fin r, s i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hs (Finsupp.ext hall)
    rcases hex with ⟨i, hi⟩
    have hcoeff := congrArg (fun g : MvPolynomial (Fin r) k =>
      g.coeff (s - Finsupp.single i 1)) (h i)
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv] at hcoeff
    have hadd : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [hji]
    rw [hadd] at hcoeff
    have hsi : ((s - Finsupp.single i 1 : Fin r →₀ ℕ) i : k) + 1 = (s i : k) := by
      have hnat : (s - Finsupp.single i 1 : Fin r →₀ ℕ) i + 1 = s i := by simp; omega
      exact_mod_cast hnat
    rw [hsi] at hcoeff
    have hcast : ((s i : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr hi
    exact (mul_eq_zero.mp hcoeff).resolve_right hcast

private theorem part1_affine_density (k : Type) [Field k] [CharZero k] (r p q : ℕ)
    (M : Submodule k (Fin p → MvPolynomial (Fin r) k)) [Module.Finite k M]
    (L : M →ₗ[k] (Fin q → MvPolynomial (Fin r) k)) :
    ∃ (T : (Fin p → MvPolynomial (Fin r) k) →ₗ[k] (Fin q → MvPolynomial (Fin r) k))
      (n : ℕ), IsDiffOp k (MvPolynomial (Fin r) k) n T ∧ ∀ m : M, T m.1 = L m := by
  let A := MvPolynomial (Fin r) k
  let P := Fin p → A
  by_cases hp : p = 0
  · subst hp
    refine ⟨0, 0, isDiffOp_zero_op 0, fun m => ?_⟩
    have hm : m = 0 := Subtype.ext (funext fun i => Fin.elim0 i)
    subst hm
    simp
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    let i₀ : Fin p := ⟨0, hp_pos⟩
    let D := diffOpSubalgebra k A P
    let liftEntry (j i : Fin p) (S : A →ₗ[k] A) : P →ₗ[k] P :=
      { toFun := fun u t => if t = j then S (u i) else 0
        map_add' := fun u v => funext fun t => by
          show (if t = j then S (u i + v i) else 0) =
            (if t = j then S (u i) else 0) + (if t = j then S (v i) else 0)
          by_cases ht : t = j <;> simp [ht]
        map_smul' := fun c u => funext fun t => by
          show (if t = j then S (c • u i) else 0) =
            c • (if t = j then S (u i) else 0)
          by_cases ht : t = j <;> simp [ht] }
    have hlift_diff : ∀ (j i : Fin p) {n : ℕ} {S : A →ₗ[k] A},
        IsDiffOp k A n S → IsDiffOp k A n (liftEntry j i S) := by
      intro j i n
      induction n with
      | zero =>
        intro S hS a u
        funext t
        show (if t = j then S (a * u i) else 0) = a * (if t = j then S (u i) else 0)
        by_cases ht : t = j
        · simp only [ht, ↓reduceIte]
          exact hS a (u i)
        · simp [ht]
      | succ n ih =>
        intro S hS a
        have hcomm : diffOpCommutator k A a (liftEntry j i S) =
            liftEntry j i (diffOpCommutator k A a S) :=
          LinearMap.ext fun u => funext fun t => by
            show (if t = j then S (a * u i) else 0) - a * (if t = j then S (u i) else 0) =
              if t = j then S (a * u i) - a * S (u i) else 0
            by_cases ht : t = j <;> simp [ht]
        rw [hcomm]
        exact ih (hS a)
    have hSimple : IsSimpleModule D P := by
      have : Nontrivial (Submodule D P) := by
        refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
        have h1 : (fun _ : Fin p => (1 : A)) ∈ (⊥ : Submodule D P) := by rw [h]; trivial
        exact one_ne_zero (congrFun h1 i₀)
      have : IsSimpleOrder (Submodule D P) := ⟨fun N => by
      by_cases hN : N = ⊥
      · exact Or.inl hN
      · right
        rw [eq_top_iff]
        intro w _
        have hex : ∃ v ∈ N, v ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hN
          rw [eq_bot_iff]
          exact hall
        rcases hex with ⟨v, hvN, hv_ne⟩
        have hex_i : ∃ i : Fin p, v i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hv_ne (funext hall)
        rcases hex_i with ⟨i, hi⟩
        rcases mvPoly_exists_diffOp_to_one (v i) hi with ⟨Tf, n, hTf, hTfv⟩
        let T : P →ₗ[k] P :=
          ∑ j : Fin p, liftEntry j i ((LinearMap.mulLeft k (w j)).comp Tf)
        have hT_diff : IsDiffOp k A n T := by
          refine isDiffOp_finset_sum Finset.univ _ fun j _ => ?_
          have hmul : IsDiffOp k A 0 (LinearMap.mulLeft k (w j)) := fun a x => by
            simp [smul_eq_mul, mul_left_comm]
          have hcomp := isDiffOp_comp hmul hTf
          simpa [Nat.zero_add] using hlift_diff j i hcomp
        have hTv : T v = w := by
          funext t
          dsimp only [T]
          rw [LinearMap.sum_apply]
          have hsum : ∀ (s : Finset (Fin p)) (F : Fin p → P),
              (∑ x ∈ s, F x) t = ∑ x ∈ s, F x t := fun s F => Finset.sum_apply t s F
          rw [hsum]
          simp [liftEntry, hTfv]
        have hmem : (⟨T, ⟨n, hT_diff⟩⟩ : D) • v ∈ N := N.smul_mem ⟨T, ⟨n, hT_diff⟩⟩ hvN
        change T v ∈ N at hmem
        rwa [hTv] at hmem⟩
      exact ⟨⟩
    -- Note: IsSimpleOrder also needs Nontrivial (Submodule D P) if constructor needs 2 fields;
    -- Wait: let's check Nontrivial (Submodule D P) is inferred from Nontrivial P? No, let's check!
    have hEnd : ∀ Φ : P →ₗ[D] P, ∃ c : k, ∀ v : P, Φ v = c • v := by
      intro Φ
      let e0 : P := fun t => if t = i₀ then 1 else 0
      let E (j i : Fin p) : D :=
        ⟨liftEntry j i LinearMap.id, ⟨0, hlift_diff j i isDiffOp_id⟩⟩
      let mulA (a : A) : D :=
        ⟨Algebra.lsmul k A P a, ⟨0, fun b u => funext fun t => by
          change a * (b * u t) = b * (a * u t); ring⟩⟩
      let c0 : A := (Φ e0) i₀
      have hΦ_eq : ∀ u : P, Φ u = c0 • u := by
        intro u
        have hu : u = ∑ j : Fin p, (mulA (u j)) • (E j i₀ • e0) := by
          funext t
          rw [Finset.sum_apply]
          have hterm : ∀ j : Fin p, ((mulA (u j)) • (E j i₀ • e0)) t =
              u j * (if t = j then 1 else 0) := fun j => by
            change u j * (if t = j then (if i₀ = i₀ then 1 else 0) else 0) = _
            simp
          simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hΦu : Φ u = ∑ j : Fin p, (mulA (u j)) • (E j i₀ • Φ e0) := by
          conv_lhs => rw [hu]
          simp only [map_sum, map_smul]
        rw [hΦu]
        funext t
        rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hterm : ∀ j : Fin p, ((mulA (u j)) • (E j i₀ • Φ e0)) t =
            u j * (if t = j then c0 else 0) := fun j => by
          change u j * (if t = j then (Φ e0) i₀ else 0) = _
          rfl
        simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_comm]
      have hpderiv : ∀ s : Fin r, MvPolynomial.pderiv s c0 = 0 := by
        intro s
        let dOp : P →ₗ[k] P :=
          ∑ j : Fin p, liftEntry j j (MvPolynomial.pderiv s).toLinearMap
        have hdOp_diff : IsDiffOp k A 1 dOp :=
          isDiffOp_finset_sum Finset.univ _ fun j _ =>
            hlift_diff j j (isDiffOp_derivation (MvPolynomial.pderiv s))
        let dOpD : D := ⟨dOp, ⟨1, hdOp_diff⟩⟩
        have hcomm := congrFun (Φ.map_smul dOpD e0) i₀
        have hde0 : dOpD • e0 = 0 := by
          funext t
          change (∑ j : Fin p, liftEntry j j (MvPolynomial.pderiv s).toLinearMap) e0 t = 0
          rw [LinearMap.sum_apply, Finset.sum_apply]
          have hterm : ∀ j : Fin p, liftEntry j j (MvPolynomial.pderiv s).toLinearMap e0 t = 0 := fun j => by
            change (if t = j then MvPolynomial.pderiv s (if j = i₀ then 1 else 0) else 0) = 0
            by_cases h1 : t = j
            · by_cases h2 : j = i₀ <;> simp [h1, h2]
            · simp [h1]
          simp [hterm]
        rw [hde0, map_zero, Pi.zero_apply] at hcomm
        have hRHS : (dOpD • Φ e0) i₀ = MvPolynomial.pderiv s c0 := by
          change (∑ j : Fin p, liftEntry j j (MvPolynomial.pderiv s).toLinearMap) (Φ e0) i₀ = _
          rw [LinearMap.sum_apply, Finset.sum_apply]
          simp [liftEntry, c0]
        rw [hRHS] at hcomm
        exact hcomm.symm
      have hc0 : c0 = MvPolynomial.C (c0.coeff 0) :=
        mvPoly_pderiv_eq_zero_imp_const c0 hpderiv
      refine ⟨c0.coeff 0, fun u => ?_⟩
      rw [hΦ_eq u]
      conv_lhs => rw [hc0]
      funext t
      change MvPolynomial.C (c0.coeff 0) * u t = (c0.coeff 0) • u t
      exact (MvPolynomial.smul_eq_C_mul _ _).symm
    have hTower : IsScalarTower k D P := ⟨fun c d u => by
      change ((c • d.1) u) = c • (d.1 u); rfl⟩
    have hcoord : ∀ j : Fin q, ∃ d : D, ∀ m : M, (d.1 m.1) i₀ = (L m) j := by
      intro j
      let Lj : M →ₗ[k] P :=
        { toFun := fun m _ => (L m) j
          map_add' := fun m₁ m₂ => funext fun _ => by
            change (L (m₁ + m₂)) j = (L m₁) j + (L m₂) j
            rw [map_add]; rfl
          map_smul' := fun c m => funext fun _ => by
            change (L (c • m)) j = c • (L m) j
            rw [map_smul]; rfl }
      rcases @part3_jacobson_density k D P _ _ _ _ _ _ hTower hSimple hEnd M _ Lj with ⟨d, hd⟩
      exact ⟨d, fun m => congrFun (hd m) i₀⟩
    choose d hd using hcoord
    let T : P →ₗ[k] (Fin q → A) :=
      { toFun := fun u j => (d j).1 u i₀
        map_add' := fun u v => funext fun j => by
          change (d j).1 (u + v) i₀ = (d j).1 u i₀ + (d j).1 v i₀
          rw [map_add]; rfl
        map_smul' := fun c u => funext fun j => by
          change (d j).1 (c • u) i₀ = c • (d j).1 u i₀
          rw [map_smul]; rfl }
    have hT_diff : ∃ n : ℕ, IsDiffOp k A n T := by
      choose ord hord using fun j : Fin q => (d j).2
      let N : ℕ := Finset.univ.sup ord
      refine ⟨N, ?_⟩
      have hcoord_op : ∀ j : Fin q, IsDiffOp k A N
          ((LinearMap.proj i₀).comp (d j).1) := by
        intro j
        have hproj : IsDiffOp k A 0 (LinearMap.proj (R := k) (φ := fun _ : Fin p => A) i₀) :=
          fun a u => rfl
        have hcomp := isDiffOp_comp hproj (hord j)
        rw [Nat.zero_add] at hcomp
        exact isDiffOp_mono (Finset.le_sup (Finset.mem_univ j)) hcomp
      suffices ∀ (n : ℕ) (f : Fin q → (P →ₗ[k] A)),
          (∀ j, IsDiffOp k A n (f j)) →
          IsDiffOp k A n (LinearMap.pi f) by
        exact this N (fun j => (LinearMap.proj i₀).comp (d j).1) hcoord_op
      intro n
      induction n with
      | zero =>
        intro f hf a u
        funext j
        exact hf j a u
      | succ n ih =>
        intro f hf a
        have hcomm : diffOpCommutator k A a (LinearMap.pi f) =
            LinearMap.pi (fun j => diffOpCommutator k A a (f j)) :=
          LinearMap.ext fun u => funext fun j => rfl
        rw [hcomm]
        exact ih (fun j => diffOpCommutator k A a (f j)) (fun j => hf j a)
    rcases hT_diff with ⟨n, hn⟩
    exact ⟨T, n, hn, fun m => funext fun j => hd j m⟩

/-! ### Part 2: Smooth Projective Elliptic Curve `C : y^2 = x^3 - x` -/

open Classical in
private noncomputable def ellPoleOrder {k : Type} [Field k] (f : EllRing k) : ℕ :=
  if f = 0 then 0
  else if f.im = 0 then 2 * f.re.natDegree
  else if f.re = 0 then 2 * f.im.natDegree + 3
  else max (2 * f.re.natDegree) (2 * f.im.natDegree + 3)

private theorem ellRing_mul_re_im {k : Type} [Field k] (f g : EllRing k) :
    (f * g).re = f.re * g.re + (Polynomial.X ^ 3 - Polynomial.X) * (f.im * g.im) ∧
    (f * g).im = f.re * g.im + f.im * g.re := by
  constructor
  · simp [QuadraticAlgebra.re_mul]; ring
  · simp [QuadraticAlgebra.im_mul]

private theorem poly_natDegree_X3_sub_X {k : Type} [Field k] :
    (Polynomial.X ^ 3 - Polynomial.X : Polynomial k).natDegree = 3 := by
  have h1 : (Polynomial.X ^ 3 : Polynomial k).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h2 : (Polynomial.X : Polynomial k).natDegree = 1 := Polynomial.natDegree_X
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, h2]; norm_num), h1]

private theorem poly_X3_sub_X_ne_zero {k : Type} [Field k] :
    (Polynomial.X ^ 3 - Polynomial.X : Polynomial k) ≠ 0 := by
  intro h
  have := poly_natDegree_X3_sub_X (k := k)
  rw [h, Polynomial.natDegree_zero] at this
  norm_num at this

private theorem ellPoleOrder_re_le {k : Type} [Field k] (f : EllRing k) (hre : f.re ≠ 0) :
    2 * f.re.natDegree ≤ ellPoleOrder f := by
  have hf : f ≠ 0 := fun h => hre (by rw [h]; rfl)
  unfold ellPoleOrder
  rw [if_neg hf]
  by_cases him : f.im = 0
  · rw [if_pos him]
  · rw [if_neg him, if_neg hre]; exact le_max_left _ _

private theorem ellPoleOrder_im_le {k : Type} [Field k] (f : EllRing k) (him : f.im ≠ 0) :
    2 * f.im.natDegree + 3 ≤ ellPoleOrder f := by
  have hf : f ≠ 0 := fun h => him (by rw [h]; rfl)
  unfold ellPoleOrder
  rw [if_neg hf, if_neg him]
  by_cases hre : f.re = 0
  · rw [if_pos hre]
  · rw [if_neg hre]; exact le_max_right _ _

private theorem ellPoleOrder_mul {k : Type} [Field k] {f g : EllRing k}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 ∧ ellPoleOrder (f * g) = ellPoleOrder f + ellPoleOrder g := by
  set P : Polynomial k := Polynomial.X ^ 3 - Polynomial.X
  have hP_ne : P ≠ 0 := poly_X3_sub_X_ne_zero
  have hP_deg : P.natDegree = 3 := poly_natDegree_X3_sub_X
  have hclass : ∀ x : EllRing k, x ≠ 0 →
      (x.re ≠ 0 ∧ ellPoleOrder x = 2 * x.re.natDegree ∧
        (x.im = 0 ∨ 2 * x.im.natDegree + 3 < 2 * x.re.natDegree)) ∨
      (x.im ≠ 0 ∧ ellPoleOrder x = 2 * x.im.natDegree + 3 ∧
        (x.re = 0 ∨ 2 * x.re.natDegree < 2 * x.im.natDegree + 3)) := by
    intro x hx
    unfold ellPoleOrder
    rw [if_neg hx]
    by_cases him : x.im = 0
    · left
      have hre : x.re ≠ 0 := fun h => hx (QuadraticAlgebra.ext h him)
      exact ⟨hre, by rw [if_pos him], Or.inl him⟩
    · by_cases hre : x.re = 0
      · right; exact ⟨him, by rw [if_neg him, if_pos hre], Or.inl hre⟩
      · rw [if_neg him, if_neg hre]
        by_cases hlt : 2 * x.im.natDegree + 3 < 2 * x.re.natDegree
        · left; exact ⟨hre, max_eq_left (le_of_lt hlt), Or.inr hlt⟩
        · right
          have hgt : 2 * x.re.natDegree < 2 * x.im.natDegree + 3 := by omega
          exact ⟨him, max_eq_right (le_of_lt hgt), Or.inr hgt⟩
  rcases ellRing_mul_re_im f g with ⟨hmul_re, hmul_im⟩
  have hfg_bound : ∀ (n : ℕ),
      ((f * g).re = 0 ∨ 2 * (f * g).re.natDegree ≤ n) →
      ((f * g).im = 0 ∨ 2 * (f * g).im.natDegree + 3 ≤ n) →
      f * g ≠ 0 → ellPoleOrder (f * g) ≤ n := by
    intro n h1 h2 hne
    unfold ellPoleOrder
    rw [if_neg hne]
    by_cases him : (f * g).im = 0
    · rw [if_pos him]
      have hre : (f * g).re ≠ 0 := fun h => hne (QuadraticAlgebra.ext h him)
      exact h1.resolve_left hre
    · by_cases hre : (f * g).re = 0
      · rw [if_neg him, if_pos hre]
        exact h2.resolve_left him
      · rw [if_neg him, if_neg hre]
        exact max_le (h1.resolve_left hre) (h2.resolve_left him)
  -- Helper for bounding 2 * (a + b).natDegree + 3 when a + b ≠ 0
  have hsum_odd_bd : ∀ (a b : Polynomial k) (n : ℕ), a + b ≠ 0 →
      (a = 0 ∨ 2 * a.natDegree + 3 ≤ n) →
      (b = 0 ∨ 2 * b.natDegree + 3 ≤ n) →
      2 * (a + b).natDegree + 3 ≤ n := by
    intro a b n hab ha hb
    by_cases ha0 : a = 0
    · rw [ha0, zero_add] at hab ⊢; exact hb.resolve_left hab
    · by_cases hb0 : b = 0
      · rw [hb0, add_zero] at hab ⊢; exact ha.resolve_left hab
      · have hle := Polynomial.natDegree_add_le a b
        have := ha.resolve_left ha0
        have := hb.resolve_left hb0
        omega
  rcases hclass f hf with ⟨hfre, hfdeg, hfim⟩ | ⟨hfim, hfdeg, hfre⟩ <;>
  rcases hclass g hg with ⟨hgre, hgdeg, hgim⟩ | ⟨hgim, hgdeg, hgre⟩
  · -- Case 1: both even-dominant
    have hre_ne : (f * g).re ≠ 0 := by
      rw [hmul_re]
      by_cases h0 : P * (f.im * g.im) = 0
      · rw [h0, add_zero]; exact mul_ne_zero hfre hgre
      · intro heq
        have h1 : f.re * g.re = -(P * (f.im * g.im)) := eq_neg_of_add_eq_zero_left heq
        have hfi : f.im ≠ 0 := fun h => h0 (by simp [h])
        have hgi : g.im ≠ 0 := fun h => h0 (by simp [h])
        have hlt1 : 2 * f.im.natDegree + 3 < 2 * f.re.natDegree := hfim.resolve_left hfi
        have hlt2 : 2 * g.im.natDegree + 3 < 2 * g.re.natDegree := hgim.resolve_left hgi
        have hd := congrArg Polynomial.natDegree h1
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul hfre hgre,
          Polynomial.natDegree_mul hP_ne (mul_ne_zero hfi hgi),
          Polynomial.natDegree_mul hfi hgi, hP_deg] at hd
        omega
    have hre_deg : (f * g).re.natDegree = f.re.natDegree + g.re.natDegree := by
      rw [hmul_re]
      by_cases h0 : P * (f.im * g.im) = 0
      · rw [h0, add_zero, Polynomial.natDegree_mul hfre hgre]
      · have hfi : f.im ≠ 0 := fun h => h0 (by simp [h])
        have hgi : g.im ≠ 0 := fun h => h0 (by simp [h])
        have hlt1 : 2 * f.im.natDegree + 3 < 2 * f.re.natDegree := hfim.resolve_left hfi
        have hlt2 : 2 * g.im.natDegree + 3 < 2 * g.re.natDegree := hgim.resolve_left hgi
        have hlt : (P * (f.im * g.im)).natDegree < (f.re * g.re).natDegree := by
          rw [Polynomial.natDegree_mul hP_ne (mul_ne_zero hfi hgi),
            Polynomial.natDegree_mul hfi hgi, Polynomial.natDegree_mul hfre hgre, hP_deg]
          omega
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
          Polynomial.natDegree_mul hfre hgre]
    have hfg_ne : f * g ≠ 0 := fun h => hre_ne (by rw [h]; rfl)
    refine ⟨hfg_ne, le_antisymm ?_ ?_⟩
    · refine hfg_bound _ (Or.inr (by rw [hre_deg, hfdeg, hgdeg]; omega)) ?_ hfg_ne
      by_cases him0 : (f * g).im = 0
      · exact Or.inl him0
      · right
        rw [hmul_im] at him0 ⊢
        refine hsum_odd_bd _ _ _ him0 ?_ ?_
        · by_cases hgi : g.im = 0
          · left; simp [hgi]
          · right; rw [Polynomial.natDegree_mul hfre hgi, hfdeg, hgdeg]
            have := hgim.resolve_left hgi; omega
        · by_cases hfi : f.im = 0
          · left; simp [hfi]
          · right; rw [Polynomial.natDegree_mul hfi hgre, hfdeg, hgdeg]
            have := hfim.resolve_left hfi; omega
    · have hle := ellPoleOrder_re_le (f * g) hre_ne
      rw [hre_deg] at hle; rw [hfdeg, hgdeg]; omega
  · -- Case 2: f even-dominant, g odd-dominant
    have him_ne : (f * g).im ≠ 0 := by
      rw [hmul_im]
      by_cases h0 : f.im * g.re = 0
      · rw [h0, add_zero]; exact mul_ne_zero hfre hgim
      · intro heq
        have h1 : f.re * g.im = -(f.im * g.re) := eq_neg_of_add_eq_zero_left heq
        have hfi : f.im ≠ 0 := fun h => h0 (by simp [h])
        have hgr : g.re ≠ 0 := fun h => h0 (by simp [h])
        have hlt1 : 2 * f.im.natDegree + 3 < 2 * f.re.natDegree := hfim.resolve_left hfi
        have hlt2 : 2 * g.re.natDegree < 2 * g.im.natDegree + 3 := hgre.resolve_left hgr
        have hd := congrArg Polynomial.natDegree h1
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul hfre hgim,
          Polynomial.natDegree_mul hfi hgr] at hd
        omega
    have him_deg : (f * g).im.natDegree = f.re.natDegree + g.im.natDegree := by
      rw [hmul_im]
      by_cases h0 : f.im * g.re = 0
      · rw [h0, add_zero, Polynomial.natDegree_mul hfre hgim]
      · have hfi : f.im ≠ 0 := fun h => h0 (by simp [h])
        have hgr : g.re ≠ 0 := fun h => h0 (by simp [h])
        have hlt1 : 2 * f.im.natDegree + 3 < 2 * f.re.natDegree := hfim.resolve_left hfi
        have hlt2 : 2 * g.re.natDegree < 2 * g.im.natDegree + 3 := hgre.resolve_left hgr
        have hlt : (f.im * g.re).natDegree < (f.re * g.im).natDegree := by
          rw [Polynomial.natDegree_mul hfi hgr, Polynomial.natDegree_mul hfre hgim]; omega
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
          Polynomial.natDegree_mul hfre hgim]
    have hfg_ne : f * g ≠ 0 := fun h => him_ne (by rw [h]; rfl)
    refine ⟨hfg_ne, le_antisymm ?_ ?_⟩
    · refine hfg_bound _ ?_ (Or.inr (by rw [him_deg, hfdeg, hgdeg]; omega)) hfg_ne
      by_cases hre0 : (f * g).re = 0
      · exact Or.inl hre0
      · right
        rw [hmul_re]
        have hle := Polynomial.natDegree_add_le (f.re * g.re) (P * (f.im * g.im))
        have h1 : 2 * (f.re * g.re).natDegree ≤ ellPoleOrder f + ellPoleOrder g := by
          by_cases hgr : g.re = 0
          · simp [hgr]
          · rw [Polynomial.natDegree_mul hfre hgr, hfdeg, hgdeg]
            have := hgre.resolve_left hgr; omega
        have h2 : 2 * (P * (f.im * g.im)).natDegree ≤ ellPoleOrder f + ellPoleOrder g := by
          by_cases hfi : f.im = 0
          · simp [hfi]
          · rw [Polynomial.natDegree_mul hP_ne (mul_ne_zero hfi hgim),
              Polynomial.natDegree_mul hfi hgim, hP_deg, hfdeg, hgdeg]
            have := hfim.resolve_left hfi; omega
        change 2 * (f.re * g.re + P * (f.im * g.im)).natDegree ≤ _
        omega
    · have hle := ellPoleOrder_im_le (f * g) him_ne
      rw [him_deg] at hle; rw [hfdeg, hgdeg]; omega
  · -- Case 3: f odd-dominant, g even-dominant
    have him_ne : (f * g).im ≠ 0 := by
      rw [hmul_im]
      by_cases h0 : f.re * g.im = 0
      · rw [h0, zero_add]; exact mul_ne_zero hfim hgre
      · intro heq
        have h1 : f.im * g.re = -(f.re * g.im) := eq_neg_of_add_eq_zero_right heq
        have hfr : f.re ≠ 0 := fun h => h0 (by simp [h])
        have hgi : g.im ≠ 0 := fun h => h0 (by simp [h])
        have hlt1 : 2 * f.re.natDegree < 2 * f.im.natDegree + 3 := hfre.resolve_left hfr
        have hlt2 : 2 * g.im.natDegree + 3 < 2 * g.re.natDegree := hgim.resolve_left hgi
        have hd := congrArg Polynomial.natDegree h1
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul hfim hgre,
          Polynomial.natDegree_mul hfr hgi] at hd
        omega
    have him_deg : (f * g).im.natDegree = f.im.natDegree + g.re.natDegree := by
      rw [hmul_im]
      by_cases h0 : f.re * g.im = 0
      · rw [h0, zero_add, Polynomial.natDegree_mul hfim hgre]
      · have hfr : f.re ≠ 0 := fun h => h0 (by simp [h])
        have hgi : g.im ≠ 0 := fun h => h0 (by simp [h])
        have hlt1 : 2 * f.re.natDegree < 2 * f.im.natDegree + 3 := hfre.resolve_left hfr
        have hlt2 : 2 * g.im.natDegree + 3 < 2 * g.re.natDegree := hgim.resolve_left hgi
        have hlt : (f.re * g.im).natDegree < (f.im * g.re).natDegree := by
          rw [Polynomial.natDegree_mul hfr hgi, Polynomial.natDegree_mul hfim hgre]; omega
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
          Polynomial.natDegree_mul hfim hgre]
    have hfg_ne : f * g ≠ 0 := fun h => him_ne (by rw [h]; rfl)
    refine ⟨hfg_ne, le_antisymm ?_ ?_⟩
    · refine hfg_bound _ ?_ (Or.inr (by rw [him_deg, hfdeg, hgdeg]; omega)) hfg_ne
      by_cases hre0 : (f * g).re = 0
      · exact Or.inl hre0
      · right
        rw [hmul_re]
        have hle := Polynomial.natDegree_add_le (f.re * g.re) (P * (f.im * g.im))
        have h1 : 2 * (f.re * g.re).natDegree ≤ ellPoleOrder f + ellPoleOrder g := by
          by_cases hfr : f.re = 0
          · simp [hfr]
          · rw [Polynomial.natDegree_mul hfr hgre, hfdeg, hgdeg]
            have := hfre.resolve_left hfr; omega
        have h2 : 2 * (P * (f.im * g.im)).natDegree ≤ ellPoleOrder f + ellPoleOrder g := by
          by_cases hgi : g.im = 0
          · simp [hgi]
          · rw [Polynomial.natDegree_mul hP_ne (mul_ne_zero hfim hgi),
              Polynomial.natDegree_mul hfim hgi, hP_deg, hfdeg, hgdeg]
            have := hgim.resolve_left hgi; omega
        change 2 * (f.re * g.re + P * (f.im * g.im)).natDegree ≤ _
        omega
    · have hle := ellPoleOrder_im_le (f * g) him_ne
      rw [him_deg] at hle; rw [hfdeg, hgdeg]; omega
  · -- Case 4: both odd-dominant
    have hre_ne : (f * g).re ≠ 0 := by
      rw [hmul_re]
      by_cases h0 : f.re * g.re = 0
      · rw [h0, zero_add]; exact mul_ne_zero hP_ne (mul_ne_zero hfim hgim)
      · intro heq
        have h1 : P * (f.im * g.im) = -(f.re * g.re) := eq_neg_of_add_eq_zero_right heq
        have hfr : f.re ≠ 0 := fun h => h0 (by simp [h])
        have hgr : g.re ≠ 0 := fun h => h0 (by simp [h])
        have hlt1 : 2 * f.re.natDegree < 2 * f.im.natDegree + 3 := hfre.resolve_left hfr
        have hlt2 : 2 * g.re.natDegree < 2 * g.im.natDegree + 3 := hgre.resolve_left hgr
        have hd := congrArg Polynomial.natDegree h1
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul hP_ne (mul_ne_zero hfim hgim),
          Polynomial.natDegree_mul hfim hgim, Polynomial.natDegree_mul hfr hgr, hP_deg] at hd
        omega
    have hre_deg : (f * g).re.natDegree = 3 + f.im.natDegree + g.im.natDegree := by
      rw [hmul_re]
      by_cases h0 : f.re * g.re = 0
      · rw [h0, zero_add, Polynomial.natDegree_mul hP_ne (mul_ne_zero hfim hgim),
          Polynomial.natDegree_mul hfim hgim, hP_deg]
        omega
      · have hfr : f.re ≠ 0 := fun h => h0 (by simp [h])
        have hgr : g.re ≠ 0 := fun h => h0 (by simp [h])
        have hlt1 : 2 * f.re.natDegree < 2 * f.im.natDegree + 3 := hfre.resolve_left hfr
        have hlt2 : 2 * g.re.natDegree < 2 * g.im.natDegree + 3 := hgre.resolve_left hgr
        have hlt : (f.re * g.re).natDegree < (P * (f.im * g.im)).natDegree := by
          rw [Polynomial.natDegree_mul hfr hgr,
            Polynomial.natDegree_mul hP_ne (mul_ne_zero hfim hgim),
            Polynomial.natDegree_mul hfim hgim, hP_deg]
          omega
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
          Polynomial.natDegree_mul hP_ne (mul_ne_zero hfim hgim),
          Polynomial.natDegree_mul hfim hgim, hP_deg]
        omega
    have hfg_ne : f * g ≠ 0 := fun h => hre_ne (by rw [h]; rfl)
    refine ⟨hfg_ne, le_antisymm ?_ ?_⟩
    · refine hfg_bound _ (Or.inr (by rw [hre_deg, hfdeg, hgdeg]; omega)) ?_ hfg_ne
      by_cases him0 : (f * g).im = 0
      · exact Or.inl him0
      · right
        rw [hmul_im] at him0 ⊢
        refine hsum_odd_bd _ _ _ him0 ?_ ?_
        · by_cases hfr : f.re = 0
          · left; simp [hfr]
          · right; rw [Polynomial.natDegree_mul hfr hgim, hfdeg, hgdeg]
            have := hfre.resolve_left hfr; omega
        · by_cases hgr : g.re = 0
          · left; simp [hgr]
          · right; rw [Polynomial.natDegree_mul hfim hgr, hfdeg, hgdeg]
            have := hgre.resolve_left hgr; omega
    · have hle := ellPoleOrder_re_le (f * g) hre_ne
      rw [hre_deg] at hle; rw [hfdeg, hgdeg]; omega

private theorem ellRing_noZeroDivisors (k : Type) [Field k] : NoZeroDivisors (EllRing k) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    by_contra h
    push Not at h
    exact (ellPoleOrder_mul h.1 h.2).1 hfg

private theorem ellRing_isDomain (k : Type) [Field k] : IsDomain (EllRing k) := by
  have := ellRing_noZeroDivisors k
  exact NoZeroDivisors.to_isDomain (EllRing k)

private theorem ellPoleOrder_add_le {k : Type} [Field k] (f g : EllRing k) :
    ellPoleOrder (f + g) ≤ max (ellPoleOrder f) (ellPoleOrder g) := by
  by_cases hfg : f + g = 0
  · simp [ellPoleOrder, hfg]
  · unfold ellPoleOrder
    rw [if_neg hfg]
    have hre_bd : (f + g).re ≠ 0 →
        2 * (f + g).re.natDegree ≤ max (ellPoleOrder f) (ellPoleOrder g) := by
      intro _
      have h1 : (f + g).re.natDegree ≤ max f.re.natDegree g.re.natDegree :=
        Polynomial.natDegree_add_le f.re g.re
      have hf : 2 * f.re.natDegree ≤ ellPoleOrder f := by
        by_cases h : f.re = 0
        · simp [h]
        · exact ellPoleOrder_re_le f h
      have hg : 2 * g.re.natDegree ≤ ellPoleOrder g := by
        by_cases h : g.re = 0
        · simp [h]
        · exact ellPoleOrder_re_le g h
      omega
    have him_bd : (f + g).im ≠ 0 →
        2 * (f + g).im.natDegree + 3 ≤ max (ellPoleOrder f) (ellPoleOrder g) := by
      intro him
      have h1 : (f + g).im.natDegree ≤ max f.im.natDegree g.im.natDegree :=
        Polynomial.natDegree_add_le f.im g.im
      by_cases hfi : f.im = 0
      · have hgi : g.im ≠ 0 := by
          intro h; apply him; change f.im + g.im = 0; rw [hfi, h, add_zero]
        have : (f + g).im = g.im := by change f.im + g.im = g.im; rw [hfi, zero_add]
        rw [this]
        exact le_trans (ellPoleOrder_im_le g hgi) (le_max_right _ _)
      · by_cases hgi : g.im = 0
        · have : (f + g).im = f.im := by change f.im + g.im = f.im; rw [hgi, add_zero]
          rw [this]
          exact le_trans (ellPoleOrder_im_le f hfi) (le_max_left _ _)
        · have hf := ellPoleOrder_im_le f hfi
          have hg := ellPoleOrder_im_le g hgi
          omega
    by_cases him : (f + g).im = 0
    · rw [if_pos him]
      have hre : (f + g).re ≠ 0 := fun h => hfg (QuadraticAlgebra.ext h him)
      exact hre_bd hre
    · by_cases hre : (f + g).re = 0
      · rw [if_neg him, if_pos hre]; exact him_bd him
      · rw [if_neg him, if_neg hre]; exact max_le (hre_bd hre) (him_bd him)

private theorem ellPoleOrder_one {k : Type} [Field k] : ellPoleOrder (1 : EllRing k) = 0 := by
  have h1 : (1 : EllRing k) ≠ 0 := one_ne_zero
  unfold ellPoleOrder
  rw [if_neg h1, if_pos (QuadraticAlgebra.im_one), QuadraticAlgebra.re_one, Polynomial.natDegree_one]

private theorem ellPoleOrder_ellX {k : Type} [Field k] : ellPoleOrder (ellX k) = 2 := by
  have hx : ellX k ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.re h
    simp [ellX, Polynomial.X_ne_zero] at this
  unfold ellPoleOrder
  rw [if_neg hx]
  have him : (ellX k).im = 0 := rfl
  rw [if_pos him]
  change 2 * (Polynomial.X : Polynomial k).natDegree = 2
  rw [Polynomial.natDegree_X]

private theorem ellPoleOrder_ellY {k : Type} [Field k] : ellPoleOrder (ellY k) = 3 := by
  have hy : ellY k ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.im h
    simp [ellY, QuadraticAlgebra.omega] at this
  unfold ellPoleOrder
  rw [if_neg hy]
  have him : (ellY k).im ≠ 0 := by simp [ellY, QuadraticAlgebra.omega]
  have hre : (ellY k).re = 0 := rfl
  rw [if_neg him, if_pos hre]
  change 2 * (1 : Polynomial k).natDegree + 3 = 3
  simp

private theorem ellY_ne_zero {k : Type} [Field k] : ellY k ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.im h
  simp [ellY, QuadraticAlgebra.omega] at this

private theorem ellX_ne_zero {k : Type} [Field k] : ellX k ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.re h
  simp [ellX, Polynomial.X_ne_zero] at this

private theorem ellRing_algebraMap_re_im {k : Type} [Field k] (c : k) :
    (algebraMap k (EllRing k) c).re = Polynomial.C c ∧
    (algebraMap k (EllRing k) c).im = 0 := ⟨rfl, rfl⟩

private theorem ellRing_algebraMap_ne_zero {k : Type} [Field k] {c : k} (hc : c ≠ 0) :
    algebraMap k (EllRing k) c ≠ 0 := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  rw [(ellRing_algebraMap_re_im c).1] at hre
  exact hc (Polynomial.C_eq_zero.mp hre)

private theorem ellPoleOrder_pow {k : Type} [Field k] {f : EllRing k} (hf : f ≠ 0) (m : ℕ) :
    f ^ m ≠ 0 ∧ ellPoleOrder (f ^ m) = m * ellPoleOrder f := by
  induction m with
  | zero => exact ⟨one_ne_zero, by simpa using ellPoleOrder_one⟩
  | succ m ih =>
    rw [pow_succ]
    rcases ellPoleOrder_mul ih.1 hf with ⟨hne, hdeg⟩
    exact ⟨hne, by rw [hdeg, ih.2, Nat.succ_mul]⟩

private theorem ellPoleOrder_eq_zero_iff {k : Type} [Field k] (f : EllRing k) :
    ellPoleOrder f = 0 ↔ ∃ c : k, f = algebraMap k (EllRing k) c := by
  constructor
  · intro h
    by_cases hf : f = 0
    · exact ⟨0, by rw [hf, map_zero]⟩
    · have him : f.im = 0 := by
        by_contra hne
        have := ellPoleOrder_im_le f hne
        omega
      have hre : f.re.natDegree = 0 := by
        by_cases h0 : f.re = 0
        · simp [h0]
        · have := ellPoleOrder_re_le f h0; omega
      refine ⟨f.re.coeff 0, ?_⟩
      apply QuadraticAlgebra.ext
      · exact Polynomial.eq_C_of_natDegree_eq_zero hre
      · exact him
  · rintro ⟨c, rfl⟩
    by_cases hc : c = 0
    · subst hc; simp [ellPoleOrder]
    · have hne : algebraMap k (EllRing k) c ≠ 0 := ellRing_algebraMap_ne_zero hc
      unfold ellPoleOrder
      rw [if_neg hne, if_pos (ellRing_algebraMap_re_im c).2, (ellRing_algebraMap_re_im c).1]
      simp

private theorem ellPoleOrder_le_two_iff {k : Type} [Field k] (f : EllRing k) :
    ellPoleOrder f ≤ 2 ↔ ∃ c₀ c₁ : k, f = algebraMap k (EllRing k) c₀ + c₁ • ellX k := by
  constructor
  · intro h
    have him : f.im = 0 := by
      by_contra hne
      have := ellPoleOrder_im_le f hne
      omega
    have hre : f.re.natDegree ≤ 1 := by
      by_cases h0 : f.re = 0
      · simp [h0]
      · have := ellPoleOrder_re_le f h0; omega
    refine ⟨f.re.coeff 0, f.re.coeff 1, ?_⟩
    apply QuadraticAlgebra.ext
    · have hxre : (ellX k).re = Polynomial.X := rfl
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
        (ellRing_algebraMap_re_im _).1, hxre, Polynomial.smul_eq_C_mul]
      exact (Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hre)).trans
        (by ring)
    · have hxim : (ellX k).im = 0 := rfl
      simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
        (ellRing_algebraMap_re_im _).2, hxim, smul_zero, add_zero]
      exact him
  · rintro ⟨c₀, c₁, rfl⟩
    have h0 : ellPoleOrder (algebraMap k (EllRing k) c₀) = 0 :=
      (ellPoleOrder_eq_zero_iff _).mpr ⟨c₀, rfl⟩
    have h1 : ellPoleOrder (c₁ • ellX k) ≤ 2 := by
      by_cases hc₁ : c₁ = 0
      · subst hc₁; simp [ellPoleOrder]
      · rw [Algebra.smul_def,
          (ellPoleOrder_mul (ellRing_algebraMap_ne_zero hc₁) ellX_ne_zero).2,
          (ellPoleOrder_eq_zero_iff _).mpr ⟨c₁, rfl⟩, zero_add, ellPoleOrder_ellX]
    exact le_trans (ellPoleOrder_add_le _ _) (max_le (by omega) h1)

private theorem algebraMap_ellOverlap_injective (k : Type) [Field k] :
    Function.Injective (algebraMap (EllRing k) (EllOverlap k)) := by
  have := ellRing_isDomain k
  exact IsLocalization.injective (EllOverlap k)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ellY_ne_zero))

private def HasNonposPole (k : Type) [Field k] (h : EllOverlap k) : Prop :=
  ∃ (f : EllRing k) (m : ℕ),
    h = algebraMap (EllRing k) (EllOverlap k) f * (IsLocalization.Away.invSelf (ellY k)) ^ m ∧
    (f = 0 ∨ ellPoleOrder f ≤ 3 * m)

private theorem ellChart1_subset_nonposPole (k : Type) [Field k] :
    ∀ h ∈ ellChart1 k, HasNonposPole k h := by
  let S : Subalgebra k (EllOverlap k) :=
    { carrier := { h | HasNonposPole k h }
      mul_mem' := by
        rintro _ _ ⟨f₁, m₁, rfl, h1⟩ ⟨f₂, m₂, rfl, h2⟩
        refine ⟨f₁ * f₂, m₁ + m₂, ?_, ?_⟩
        · rw [map_mul, pow_add]; ring
        · by_cases hf1 : f₁ = 0
          · left; simp [hf1]
          · by_cases hf2 : f₂ = 0
            · left; simp [hf2]
            · right
              rw [(ellPoleOrder_mul hf1 hf2).2]
              have := h1.resolve_left hf1
              have := h2.resolve_left hf2
              omega
      one_mem' := ⟨1, 0, by simp, Or.inr (by simp [ellPoleOrder_one])⟩
      add_mem' := by
        rintro _ _ ⟨f₁, m₁, rfl, h1⟩ ⟨f₂, m₂, rfl, h2⟩
        let invY := IsLocalization.Away.invSelf (S := EllOverlap k) (ellY k)
        have hmulY : algebraMap (EllRing k) (EllOverlap k) (ellY k) * invY = 1 :=
          IsLocalization.Away.mul_invSelf (S := EllOverlap k) (ellY k)
        refine ⟨f₁ * (ellY k) ^ m₂ + f₂ * (ellY k) ^ m₁, m₁ + m₂, ?_, ?_⟩
        · rw [map_add, map_mul, map_mul, map_pow, map_pow, add_mul, pow_add]
          have h1' : algebraMap (EllRing k) (EllOverlap k) f₁ *
              algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ m₂ * (invY ^ m₁ * invY ^ m₂) =
              algebraMap (EllRing k) (EllOverlap k) f₁ * invY ^ m₁ := by
            calc
              algebraMap (EllRing k) (EllOverlap k) f₁ *
                  algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ m₂ * (invY ^ m₁ * invY ^ m₂)
                = algebraMap (EllRing k) (EllOverlap k) f₁ * invY ^ m₁ *
                  (algebraMap (EllRing k) (EllOverlap k) (ellY k) * invY) ^ m₂ := by
                    rw [mul_pow]; ring
              _ = algebraMap (EllRing k) (EllOverlap k) f₁ * invY ^ m₁ := by
                    rw [hmulY, one_pow, mul_one]
          have h2' : algebraMap (EllRing k) (EllOverlap k) f₂ *
              algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ m₁ * (invY ^ m₁ * invY ^ m₂) =
              algebraMap (EllRing k) (EllOverlap k) f₂ * invY ^ m₂ := by
            calc
              algebraMap (EllRing k) (EllOverlap k) f₂ *
                  algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ m₁ * (invY ^ m₁ * invY ^ m₂)
                = algebraMap (EllRing k) (EllOverlap k) f₂ * invY ^ m₂ *
                  (algebraMap (EllRing k) (EllOverlap k) (ellY k) * invY) ^ m₁ := by
                    rw [mul_pow]; ring
              _ = algebraMap (EllRing k) (EllOverlap k) f₂ * invY ^ m₂ := by
                    rw [hmulY, one_pow, mul_one]
          rw [h1', h2']
        · right
          refine le_trans (ellPoleOrder_add_le _ _) (max_le ?_ ?_)
          · by_cases hf1 : f₁ = 0
            · simp [hf1, ellPoleOrder]
            · have hy := ellPoleOrder_pow (ellY_ne_zero (k := k)) m₂
              rw [(ellPoleOrder_mul hf1 hy.1).2, hy.2, ellPoleOrder_ellY]
              have := h1.resolve_left hf1; omega
          · by_cases hf2 : f₂ = 0
            · simp [hf2, ellPoleOrder]
            · have hy := ellPoleOrder_pow (ellY_ne_zero (k := k)) m₁
              rw [(ellPoleOrder_mul hf2 hy.1).2, hy.2, ellPoleOrder_ellY]
              have := h2.resolve_left hf2; omega
      zero_mem' := ⟨0, 0, by simp, Or.inl rfl⟩
      algebraMap_mem' := fun c =>
        ⟨algebraMap k (EllRing k) c, 0, by
          simp [IsScalarTower.algebraMap_apply k (EllRing k) (EllOverlap k)],
          Or.inr (by rw [(ellPoleOrder_eq_zero_iff _).mpr ⟨c, rfl⟩])⟩ }
  have hle : ellChart1 k ≤ S := by
    unfold ellChart1
    rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨ellX k, 1, by simp, Or.inr (by rw [ellPoleOrder_ellX]; omega)⟩
    · exact ⟨1, 1, by simp, Or.inr (by rw [ellPoleOrder_one]; omega)⟩
  exact fun h hh => hle hh

private theorem ellOverlap_eq_mul_invY_pow {k : Type} [Field k] {a b : EllRing k} {m : ℕ}
    (h : algebraMap (EllRing k) (EllOverlap k) a =
      algebraMap (EllRing k) (EllOverlap k) b * (IsLocalization.Away.invSelf (ellY k)) ^ m) :
    a * (ellY k) ^ m = b := by
  have hmulY : algebraMap (EllRing k) (EllOverlap k) (ellY k) *
      IsLocalization.Away.invSelf (S := EllOverlap k) (ellY k) = 1 :=
    IsLocalization.Away.mul_invSelf (S := EllOverlap k) (ellY k)
  apply algebraMap_ellOverlap_injective k
  rw [map_mul, map_pow, h, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
    hmulY, one_pow, mul_one]

private theorem ellY_sq (k : Type) [Field k] :
    (ellY k) ^ 2 = (ellX k) ^ 3 - ellX k := by
  apply QuadraticAlgebra.ext
  · simp [ellY, ellX, pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  · simp [ellY, ellX, pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private theorem ellGlobalSectionsF_eq (k : Type) [Field k] :
    ellGlobalSectionsF k = Submodule.span k {(1 : EllOverlap k)} := by
  apply le_antisymm
  · intro h ⟨h0, h1⟩
    rcases h0 with ⟨f, rfl⟩
    rcases ellChart1_subset_nonposPole k _ h1 with ⟨g, m, heq, hgm⟩
    have hmul : f * (ellY k) ^ m = g := ellOverlap_eq_mul_invY_pow heq
    have hord : ellPoleOrder f = 0 := by
      by_cases hf : f = 0
      · simp [ellPoleOrder, hf]
      · have hy := ellPoleOrder_pow (ellY_ne_zero (k := k)) m
        have hne := (ellPoleOrder_mul hf hy.1).1
        rw [hmul] at hne
        have hle := hgm.resolve_left hne
        have hdeg := (ellPoleOrder_mul hf hy.1).2
        rw [hmul, hy.2, ellPoleOrder_ellY] at hdeg
        omega
    rcases (ellPoleOrder_eq_zero_iff f).mp hord with ⟨c, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k (EllRing k) (EllOverlap k)]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨(ellChart0 k).one_mem, (ellChart1 k).one_mem⟩

private theorem ellGlobalSectionsE_eq (k : Type) [Field k] :
    ellGlobalSectionsE k =
      Submodule.span k {(1 : EllOverlap k), algebraMap (EllRing k) (EllOverlap k) (ellX k)} := by
  let x₀₁ : EllOverlap k := algebraMap (EllRing k) (EllOverlap k) (ellX k)
  let invY : EllOverlap k := IsLocalization.Away.invSelf (ellY k)
  let u : EllOverlap k := x₀₁ * invY
  have hu_mem : u ∈ ellChart1 k := Algebra.subset_adjoin (by simp [u, x₀₁, invY])
  have hw_mem : invY ∈ ellChart1 k := Algebra.subset_adjoin (by simp [invY])
  have h1_E1 : (1 : EllOverlap k) ∈ ellBundleE1 k := by
    refine ⟨u ^ 2 - invY ^ 2, (ellChart1 k).sub_mem ((ellChart1 k).pow_mem hu_mem 2)
      ((ellChart1 k).pow_mem hw_mem 2), ?_⟩
    dsimp [u, x₀₁, invY]
    have hsq := congrArg (algebraMap (EllRing k) (EllOverlap k)) (ellY_sq k)
    simp only [map_pow, map_sub] at hsq
    have hmulY : algebraMap (EllRing k) (EllOverlap k) (ellY k) * invY = 1 :=
      IsLocalization.Away.mul_invSelf (S := EllOverlap k) (ellY k)
    calc
      algebraMap (EllRing k) (EllOverlap k) (ellX k) *
          ((algebraMap (EllRing k) (EllOverlap k) (ellX k) * invY) ^ 2 - invY ^ 2)
        = (algebraMap (EllRing k) (EllOverlap k) (ellX k) ^ 3 -
            algebraMap (EllRing k) (EllOverlap k) (ellX k)) * invY ^ 2 := by ring
      _ = algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ 2 * invY ^ 2 := by rw [← hsq]
      _ = (algebraMap (EllRing k) (EllOverlap k) (ellY k) * invY) ^ 2 := by rw [← mul_pow]
      _ = 1 := by rw [hmulY, one_pow]
  have hx_E1 : x₀₁ ∈ ellBundleE1 k := ⟨1, (ellChart1 k).one_mem, by simp [x₀₁]⟩
  apply le_antisymm
  · intro h ⟨h0, h1⟩
    rcases h0 with ⟨f, rfl⟩
    rcases h1 with ⟨g₁, hg₁, heq_g⟩
    rcases ellChart1_subset_nonposPole k g₁ hg₁ with ⟨g, m, rfl, hgm⟩
    have heq' : algebraMap (EllRing k) (EllOverlap k) f =
        algebraMap (EllRing k) (EllOverlap k) (ellX k * g) * invY ^ m := by
      simpa [LinearMap.mulLeft_apply, map_mul, mul_assoc, invY] using heq_g.symm
    have hmul : f * (ellY k) ^ m = ellX k * g := ellOverlap_eq_mul_invY_pow heq'
    have hord : ellPoleOrder f ≤ 2 := by
      by_cases hf : f = 0
      · simp [ellPoleOrder, hf]
      · have hy := ellPoleOrder_pow (ellY_ne_zero (k := k)) m
        have hne := (ellPoleOrder_mul hf hy.1).1
        rw [hmul] at hne
        have hg_ne : g ≠ 0 := fun h => hne (by simp [h])
        have hle := hgm.resolve_left hg_ne
        have hdeg1 := (ellPoleOrder_mul hf hy.1).2
        have hdeg2 := (ellPoleOrder_mul (ellX_ne_zero (k := k)) hg_ne).2
        rw [hmul, hdeg2, ellPoleOrder_ellX, hy.2, ellPoleOrder_ellY] at hdeg1
        omega
    rcases (ellPoleOrder_le_two_iff f).mp hord with ⟨c₀, c₁, rfl⟩
    rw [Submodule.mem_span_pair]
    refine ⟨c₀, c₁, ?_⟩
    simp only [map_add, Algebra.smul_def, mul_one,
      IsScalarTower.algebraMap_apply k (EllRing k) (EllOverlap k), map_mul]
    rfl
  · rw [Submodule.span_le]
    intro h hh
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    rcases hh with rfl | rfl
    · exact ⟨(ellChart0 k).one_mem, h1_E1⟩
    · exact ⟨⟨ellX k, rfl⟩, hx_E1⟩

private theorem ellGlobalSections_finranks (k : Type) [Field k] :
    Module.Finite k (ellGlobalSectionsE k) ∧
    Module.finrank k (ellGlobalSectionsE k) = 2 ∧
    Module.finrank k (ellGlobalSectionsF k) = 1 := by
  have h1_ne : (1 : EllOverlap k) ≠ 0 := by
    intro h
    have h10 : algebraMap (EllRing k) (EllOverlap k) 1 =
        algebraMap (EllRing k) (EllOverlap k) 0 := by rw [map_one, map_zero]; exact h
    exact one_ne_zero (algebraMap_ellOverlap_injective k h10)
  have hF : Module.finrank k (ellGlobalSectionsF k) = 1 := by
    rw [ellGlobalSectionsF_eq k]
    exact finrank_span_singleton h1_ne
  let v : Fin 2 → EllOverlap k := ![1, algebraMap (EllRing k) (EllOverlap k) (ellX k)]
  have hv_lin : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • (1 : EllOverlap k) +
        g 1 • algebraMap (EllRing k) (EllOverlap k) (ellX k) = 0 := by
      simpa [v, Fin.sum_univ_two] using hg
    have hring : algebraMap (EllRing k) (EllOverlap k)
        (algebraMap k (EllRing k) (g 0) + g 1 • ellX k) = 0 := by
      simpa [map_add, map_smul, Algebra.smul_def,
        IsScalarTower.algebraMap_apply k (EllRing k) (EllOverlap k)] using hsum
    have h0 : algebraMap k (EllRing k) (g 0) + g 1 • ellX k = 0 :=
      algebraMap_ellOverlap_injective k (by rw [hring, map_zero])
    have hre := congrArg QuadraticAlgebra.re h0
    have hxre : (ellX k).re = Polynomial.X := rfl
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_zero,
      (ellRing_algebraMap_re_im _).1, hxre, Polynomial.smul_eq_C_mul] at hre
    have hg0 : g 0 = 0 := by
      have := congrArg (fun p : Polynomial k => p.coeff 0) hre
      simpa using this
    have hg1 : g 1 = 0 := by
      have := congrArg (fun p : Polynomial k => p.coeff 1) hre
      simpa using this
    intro i; fin_cases i <;> assumption
  have hE_eq : ellGlobalSectionsE k = Submodule.span k (Set.range v) := by
    rw [ellGlobalSectionsE_eq k]
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    tauto
  have hE_fin : Module.Finite k (ellGlobalSectionsE k) := by
    rw [hE_eq]
    exact Module.Finite.span_of_finite k (Set.finite_range v)
  have hE_rank : Module.finrank k (ellGlobalSectionsE k) = 2 := by
    rw [hE_eq, finrank_span_eq_card hv_lin]
    simp
  exact ⟨hE_fin, hE_rank, hF⟩

/-! ### Global Invariant Derivation `∂` on `C : y^2 = x^3 - x` -/

private noncomputable def ellDeriv (k : Type) [Field k] :
    Derivation k (EllRing k) (EllRing k) where
  toFun f :=
    ⟨2 * Polynomial.derivative f.im * (Polynomial.X ^ 3 - Polynomial.X) +
      f.im * (3 * Polynomial.X ^ 2 - 1),
     2 * Polynomial.derivative f.re⟩
  map_add' f g := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring
  map_smul' c f := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, Polynomial.smul_eq_C_mul,
        Polynomial.derivative_C_mul, RingHom.id_apply]; ring
    · simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, Polynomial.smul_eq_C_mul,
        Polynomial.derivative_C_mul, RingHom.id_apply]; ring
  map_one_eq_zero' := by
    apply QuadraticAlgebra.ext
    · simp [QuadraticAlgebra.im_one]
    · simp [QuadraticAlgebra.re_one]
  leibniz' f g := by
    rcases ellRing_mul_re_im f g with ⟨hre, him⟩
    have hPderiv : Polynomial.derivative (Polynomial.X ^ 3 - Polynomial.X : Polynomial k) =
        3 * Polynomial.X ^ 2 - 1 := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.C_ofNat]
    rw [smul_eq_mul, smul_eq_mul]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [him, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul]
      ring
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hre, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_mul, hPderiv]
      ring

private theorem ellDeriv_ellX (k : Type) [Field k] :
    ellDeriv k (ellX k) = (2 : k) • ellY k := by
  apply QuadraticAlgebra.ext
  · simp [ellDeriv, ellX, ellY]
  · simp [ellDeriv, ellX, ellY, Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]

private theorem ellDeriv_ellY (k : Type) [Field k] :
    ellDeriv k (ellY k) = (3 : k) • (ellX k) ^ 2 - 1 := by
  apply QuadraticAlgebra.ext
  · simp [ellDeriv, ellX, ellY, sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one,
      Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]
  · simp [ellDeriv, ellX, ellY, sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]

private theorem ellBezout (k : Type) [Field k] [CharZero k] :
    ((2 : k) • ellY k) * (-(9 / 4 : k) • (ellX k * ellY k)) +
      ((3 : k) • (ellX k) ^ 2 - 1) * ((3 / 2 : k) • (ellX k) ^ 2 - 1) = 1 := by
  have hsq := ellY_sq k
  have hmul : ∀ a b : k, algebraMap k (EllRing k) a * algebraMap k (EllRing k) b =
      algebraMap k (EllRing k) (a * b) := fun a b => (map_mul _ a b).symm
  have hc1 : (2 : k) * (-(9 / 4 : k)) = -(9 / 2 : k) := by norm_num
  have hc2 : (3 : k) * (3 / 2 : k) = (9 / 2 : k) := by norm_num
  have hc3 : -(9 / 2 : k) + (9 / 2 : k) = 0 := by norm_num
  have hc4 : (9 / 2 : k) - (3 : k) - (3 / 2 : k) = 0 := by norm_num
  simp only [Algebra.smul_def]
  calc
    algebraMap k (EllRing k) 2 * ellY k * (algebraMap k (EllRing k) (-(9 / 4)) * (ellX k * ellY k)) +
        (algebraMap k (EllRing k) 3 * ellX k ^ 2 - 1) *
          (algebraMap k (EllRing k) (3 / 2) * ellX k ^ 2 - 1)
      = (algebraMap k (EllRing k) 2 * algebraMap k (EllRing k) (-(9 / 4))) *
          (ellX k * ellY k ^ 2) +
        (algebraMap k (EllRing k) 3 * algebraMap k (EllRing k) (3 / 2)) * ellX k ^ 4 -
        (algebraMap k (EllRing k) 3 + algebraMap k (EllRing k) (3 / 2)) * ellX k ^ 2 + 1 := by ring
    _ = algebraMap k (EllRing k) (-(9 / 2)) * (ellX k * (ellX k ^ 3 - ellX k)) +
        algebraMap k (EllRing k) (9 / 2) * ellX k ^ 4 -
        (algebraMap k (EllRing k) 3 + algebraMap k (EllRing k) (3 / 2)) * ellX k ^ 2 + 1 := by
          rw [hmul, hc1, hmul, hc2, hsq]
    _ = (algebraMap k (EllRing k) (-(9 / 2)) + algebraMap k (EllRing k) (9 / 2)) * ellX k ^ 4 +
        (algebraMap k (EllRing k) (9 / 2) - algebraMap k (EllRing k) 3 -
          algebraMap k (EllRing k) (3 / 2)) * ellX k ^ 2 + 1 := by
          simp only [map_neg]; ring
    _ = 1 := by
          rw [← map_add, hc3, map_zero, zero_mul, zero_add,
            ← map_sub, ← map_sub, hc4, map_zero, zero_mul, zero_add]

/-! ### Commutator Formulas for Powers of a Derivation -/

private theorem diffOpCommutator_mulLeft {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a c : A) (T : A →ₗ[k] A) :
    diffOpCommutator k A a ((LinearMap.mulLeft k c).comp T) =
      (LinearMap.mulLeft k c).comp (diffOpCommutator k A a T) :=
  LinearMap.ext fun f => by simp [diffOpCommutator, smul_eq_mul]; ring

private theorem diffOpCommutator_comp_mulLeft {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a c : A) (T : A →ₗ[k] A) :
    diffOpCommutator k A a (T.comp (LinearMap.mulLeft k c)) =
      (diffOpCommutator k A a T).comp (LinearMap.mulLeft k c) :=
  LinearMap.ext fun f => by simp [diffOpCommutator, smul_eq_mul, mul_left_comm]

private theorem diffOpCommutator_mul_arg {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a b : A) (T : A →ₗ[k] A) :
    diffOpCommutator k A (a * b) T =
      (diffOpCommutator k A a T).comp (LinearMap.mulLeft k b) +
      (LinearMap.mulLeft k a).comp (diffOpCommutator k A b T) :=
  LinearMap.ext fun f => by simp [diffOpCommutator, smul_eq_mul, mul_assoc]; ring

private theorem diffOpCommutator_deriv_pow {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (δ : Derivation k A A) (a : A) :
    ∀ n : ℕ, ∃ R : A →ₗ[k] A,
      (n ≥ 1 → IsDiffOp k A (n - 1) R) ∧
      (n = 0 → R = 0) ∧
      diffOpCommutator k A a (δ.toLinearMap ^ (n + 1)) =
        (LinearMap.mulLeft k (((n + 1 : ℕ) : A) * δ a)).comp (δ.toLinearMap ^ n) + R := by
  intro n
  induction n with
  | zero =>
    refine ⟨0, fun h => by omega, fun _ => rfl, ?_⟩
    exact LinearMap.ext fun f => by
      simp [diffOpCommutator, Module.End.one_eq_id, smul_eq_mul, Derivation.leibniz]; ring
  | succ n ih =>
    rcases ih with ⟨R, hR_ge, hR_0, hcomm⟩
    have hstep : diffOpCommutator k A a (δ.toLinearMap ^ (n + 2)) =
        δ.toLinearMap.comp (diffOpCommutator k A a (δ.toLinearMap ^ (n + 1))) +
        (LinearMap.mulLeft k (δ a)).comp (δ.toLinearMap ^ (n + 1)) := by
      have hpow : δ.toLinearMap ^ (n + 2) = δ.toLinearMap.comp (δ.toLinearMap ^ (n + 1)) := by
        rw [pow_succ', Module.End.mul_eq_comp]
      rw [hpow, diffOpCommutator_comp]
      congr 1
      exact LinearMap.ext fun f => by
        simp [diffOpCommutator, smul_eq_mul, Derivation.leibniz]; ring
    have hδmul : ∀ (c : A),
        δ.toLinearMap.comp ((LinearMap.mulLeft k c).comp (δ.toLinearMap ^ n)) =
        (LinearMap.mulLeft k c).comp (δ.toLinearMap ^ (n + 1)) +
        (LinearMap.mulLeft k (δ c)).comp (δ.toLinearMap ^ n) := by
      intro c
      refine LinearMap.ext fun f => ?_
      have hpow' : (δ.toLinearMap ^ (n + 1)) f = δ ((δ.toLinearMap ^ n) f) := by
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]; rfl
      simp [hpow', Derivation.leibniz, smul_eq_mul]; ring
    rw [hstep, hcomm, LinearMap.comp_add, hδmul]
    let R' : A →ₗ[k] A :=
      (LinearMap.mulLeft k (δ (((n + 1 : ℕ) : A) * δ a))).comp (δ.toLinearMap ^ n) +
      δ.toLinearMap.comp R
    refine ⟨R', fun _ => ?_, fun h => by omega, ?_⟩
    · apply isDiffOp_add
      · have hmul : IsDiffOp k A 0 (LinearMap.mulLeft k (δ (((n + 1 : ℕ) : A) * δ a))) :=
          fun b x => by simp [smul_eq_mul, mul_left_comm]
        have hpow := isDiffOp_pow (isDiffOp_derivation δ) n
        simpa [Nat.zero_add, mul_one] using isDiffOp_comp hmul hpow
      · cases n with
        | zero =>
          rw [hR_0 rfl, LinearMap.comp_zero]
          exact isDiffOp_zero_op 0
        | succ m =>
          have h1 := isDiffOp_comp (isDiffOp_derivation δ) (hR_ge (by omega))
          simpa [Nat.add_comm] using h1
    · exact LinearMap.ext fun f => by
        simp only [R', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          Nat.cast_add, Nat.cast_one]
        ring

private def iterComm {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a : A) : ℕ → (A →ₗ[k] A) → (A →ₗ[k] A)
  | 0, T => T
  | n + 1, T => diffOpCommutator k A a (iterComm a n T)

private theorem iterComm_succ_right {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a : A) (r : ℕ) (S : A →ₗ[k] A) :
    iterComm a (r + 1) S = iterComm a r (diffOpCommutator k A a S) := by
  induction r with
  | zero => rfl
  | succ r ihr =>
    change diffOpCommutator k A a (iterComm a (r + 1) S) = _
    rw [ihr]
    rfl

private theorem iterComm_add {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a : A) (n : ℕ) (T₁ T₂ : A →ₗ[k] A) :
    iterComm a n (T₁ + T₂) = iterComm a n T₁ + iterComm a n T₂ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterComm, ih, diffOpCommutator_add]

private theorem iterComm_neg {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a : A) (n : ℕ) (T : A →ₗ[k] A) :
    iterComm a n (-T) = -iterComm a n T := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterComm, ih, diffOpCommutator_neg]

private theorem iterComm_mulLeft {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a c : A) (n : ℕ) (T : A →ₗ[k] A) :
    iterComm a n ((LinearMap.mulLeft k c).comp T) =
      (LinearMap.mulLeft k c).comp (iterComm a n T) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterComm, ih, diffOpCommutator_mulLeft]

private theorem iterComm_comp_mulLeft {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a c : A) (n : ℕ) (T : A →ₗ[k] A) :
    iterComm a n (T.comp (LinearMap.mulLeft k c)) =
      (iterComm a n T).comp (LinearMap.mulLeft k c) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterComm, ih, diffOpCommutator_comp_mulLeft]

private theorem iterComm_zero {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a : A) (n : ℕ) : iterComm a n (0 : A →ₗ[k] A) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterComm, ih, diffOpCommutator_zero]

private theorem iterComm_eq_zero_of_isDiffOp_lt {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (a : A) {n m : ℕ} (hnm : m < n) {T : A →ₗ[k] A} (hT : IsDiffOp k A m T) :
    iterComm a n T = 0 := by
  induction n generalizing m T with
  | zero => omega
  | succ n ih =>
    rw [iterComm_succ_right]
    cases m with
    | zero =>
      have h1 : diffOpCommutator k A a T = 0 :=
        LinearMap.ext fun f => by
          change T (a • f) - a • T f = 0
          rw [hT a f, sub_self]
      rw [h1, iterComm_zero]
    | succ m =>
      exact ih (by omega) (hT a)

private theorem iterComm_deriv_pow_self {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (δ : Derivation k A A) (a : A) :
    ∀ n : ℕ, iterComm a n (δ.toLinearMap ^ n) =
      LinearMap.mulLeft k ((n.factorial : A) * (δ a) ^ n) := by
  intro n
  induction n with
  | zero => exact LinearMap.ext fun f => by simp [iterComm, Module.End.one_eq_id]
  | succ n ih =>
    rw [iterComm_succ_right]
    rcases diffOpCommutator_deriv_pow δ a n with ⟨R, hR_ge, hR_0, hcomm⟩
    rw [hcomm, iterComm_add, iterComm_mulLeft, ih]
    have hRzero : iterComm a n R = 0 := by
      cases n with
      | zero => simp [iterComm, hR_0 rfl]
      | succ m => exact iterComm_eq_zero_of_isDiffOp_lt a (by omega) (hR_ge (by omega))
    rw [hRzero, add_zero]
    exact LinearMap.ext fun f => by simp [Nat.factorial_succ, pow_succ]; ring

private theorem iterComm_finset_sum {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {ι : Type*} (s : Finset ι) (a : A) (n : ℕ) (f : ι → (A →ₗ[k] A)) :
    iterComm a n (∑ i ∈ s, f i) = ∑ i ∈ s, iterComm a n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, iterComm_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, iterComm_add, ih, Finset.sum_insert hx]

private theorem iterComm_sum_deriv {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (δ : Derivation k A A) (a : A) (n : ℕ) (c : Fin (n + 1) → A) :
    iterComm a n (∑ j : Fin (n + 1), (LinearMap.mulLeft k (c j)).comp (δ.toLinearMap ^ j.1)) =
      LinearMap.mulLeft k ((n.factorial : A) * c (Fin.last n) * (δ a) ^ n) := by
  rw [iterComm_finset_sum, Finset.sum_eq_single (Fin.last n)]
  · rw [iterComm_mulLeft, Fin.val_last, iterComm_deriv_pow_self]
    exact LinearMap.ext fun f => by simp; ring
  · intro j _ hj
    rw [iterComm_mulLeft]
    have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
    have hpow : IsDiffOp k A j.1 (δ.toLinearMap ^ j.1) := by
      simpa [mul_one] using isDiffOp_pow (isDiffOp_derivation δ) j.1
    rw [iterComm_eq_zero_of_isDiffOp_lt a hlt hpow, LinearMap.comp_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Classification of Differential Operators on `A₀ = EllRing k` -/

private theorem ellRing_adjoin_x_y (k : Type) [Field k] :
    Algebra.adjoin k ({ellX k, ellY k} : Set (EllRing k)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hpoly : ∀ p : Polynomial k,
      algebraMap (Polynomial k) (EllRing k) p ∈
        Algebra.adjoin k ({ellX k, ellY k} : Set (EllRing k)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Or.inl rfl : ellX k ∈ _)) m)
      have : algebraMap (Polynomial k) (EllRing k) (Polynomial.C a) =
          algebraMap k (EllRing k) a := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ a
  have hf : f = algebraMap (Polynomial k) (EllRing k) f.re +
      algebraMap (Polynomial k) (EllRing k) f.im * ellY k := by
    apply QuadraticAlgebra.ext
    · simp [ellY, QuadraticAlgebra.omega]
    · simp [ellY, QuadraticAlgebra.omega]
  rw [hf]
  exact Subalgebra.add_mem _ (hpoly f.re)
    (Subalgebra.mul_mem _ (hpoly f.im) (Algebra.subset_adjoin (by simp)))

private theorem ellRing_subalgebra_eq_top {k : Type} [Field k]
    (Z : Subalgebra k (EllRing k)) (hx : ellX k ∈ Z) (hy : ellY k ∈ Z) : Z = ⊤ := by
  rw [eq_top_iff, ← ellRing_adjoin_x_y k, Algebra.adjoin_le_iff]
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl <;> assumption

private theorem ellDiffOp_cancel_top {k : Type} [Field k] (m : ℕ) (u ctop : EllRing k)
    (T : EllRing k →ₗ[k] EllRing k) (a : Fin (m + 2) → EllRing k)
    (ha : diffOpCommutator k (EllRing k) u T =
      ∑ i : Fin (m + 2), (LinearMap.mulLeft k (a i)).comp ((ellDeriv k).toLinearMap ^ i.1))
    (hctop : (((m + 1 + 1 : ℕ) : EllRing k) * ellDeriv k u) * ctop = a (Fin.last (m + 1))) :
    IsDiffOp k (EllRing k) m (diffOpCommutator k (EllRing k) u
      (T - (LinearMap.mulLeft k ctop).comp ((ellDeriv k).toLinearMap ^ (m + 2)))) := by
  rw [diffOpCommutator_sub, diffOpCommutator_mulLeft, ha]
  rcases diffOpCommutator_deriv_pow (ellDeriv k) u (m + 1) with ⟨R, hR_ge, _, hcomm⟩
  rw [hcomm, LinearMap.comp_add, Fin.sum_univ_castSucc]
  have htop : (LinearMap.mulLeft k (a (Fin.last (m + 1)))).comp
      ((ellDeriv k).toLinearMap ^ (m + 1)) =
      (LinearMap.mulLeft k ctop).comp
        ((LinearMap.mulLeft k (((m + 1 + 1 : ℕ) : EllRing k) * ellDeriv k u)).comp
          ((ellDeriv k).toLinearMap ^ (m + 1))) :=
    LinearMap.ext fun f => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      have : ctop * (((m + 1 + 1 : ℕ) : EllRing k) * ellDeriv k u *
          ((ellDeriv k).toLinearMap ^ (m + 1)) f) =
          ((((m + 1 + 1 : ℕ) : EllRing k) * ellDeriv k u) * ctop) *
          ((ellDeriv k).toLinearMap ^ (m + 1)) f := by ring
      rw [this, hctop]
  rw [Fin.val_last, htop, sub_add_eq_sub_sub, add_sub_cancel_right]
  refine isDiffOp_sub ?_ ?_
  · refine isDiffOp_finset_sum Finset.univ _ fun i _ => ?_
    have hmul : IsDiffOp k (EllRing k) 0 (LinearMap.mulLeft k (a i.castSucc)) :=
      fun x y => by simp [smul_eq_mul, mul_left_comm]
    have hpow : IsDiffOp k (EllRing k) i.1 ((ellDeriv k).toLinearMap ^ i.1) := by
      simpa [mul_one] using isDiffOp_pow (isDiffOp_derivation (ellDeriv k)) i.1
    have hcomp := isDiffOp_comp hmul hpow
    rw [Nat.zero_add] at hcomp
    exact isDiffOp_mono (Nat.le_of_lt_succ i.2) hcomp
  · have hmul : IsDiffOp k (EllRing k) 0 (LinearMap.mulLeft k ctop) :=
      fun x y => by simp [smul_eq_mul, mul_left_comm]
    simpa [Nat.zero_add] using isDiffOp_comp hmul (hR_ge (by omega))

private theorem ellDiffOp_repr {k : Type} [Field k] [CharZero k] :
    ∀ (n : ℕ) (T : EllRing k →ₗ[k] EllRing k), IsDiffOp k (EllRing k) n T →
      ∃ c : Fin (n + 1) → EllRing k,
        T = ∑ j : Fin (n + 1),
          (LinearMap.mulLeft k (c j)).comp ((ellDeriv k).toLinearMap ^ j.1) := by
  have := ellRing_isDomain k
  intro n
  induction n with
  | zero =>
    intro T hT
    refine ⟨fun _ => T 1, LinearMap.ext fun f => ?_⟩
    rw [LinearMap.sum_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.mulLeft_apply]
    have := hT f 1
    simpa [smul_eq_mul, mul_comm] using this
  | succ n ih =>
    intro T hT
    rcases ih (diffOpCommutator k (EllRing k) (ellX k) T) (hT (ellX k)) with ⟨a, ha⟩
    rcases ih (diffOpCommutator k (EllRing k) (ellY k) T) (hT (ellY k)) with ⟨b, hb⟩
    let an : EllRing k := a (Fin.last n)
    let bn : EllRing k := b (Fin.last n)
    have hcompat : ((2 : k) • ellY k) * bn = ((3 : k) • (ellX k) ^ 2 - 1) * an := by
      have hrel : diffOpCommutator k (EllRing k) ((ellY k) ^ 2 - ((ellX k) ^ 3 - ellX k)) T = 0 := by
        rw [ellY_sq k, sub_self]
        exact LinearMap.ext fun f => by simp [diffOpCommutator]
      have hcomm_y2 : diffOpCommutator k (EllRing k) ((ellY k) ^ 2) T =
          (diffOpCommutator k (EllRing k) (ellY k) T).comp (LinearMap.mulLeft k (ellY k)) +
          (LinearMap.mulLeft k (ellY k)).comp (diffOpCommutator k (EllRing k) (ellY k) T) := by
        rw [sq, diffOpCommutator_mul_arg]
      have hcomm_x3 : diffOpCommutator k (EllRing k) ((ellX k) ^ 3) T =
          (diffOpCommutator k (EllRing k) (ellX k) T).comp (LinearMap.mulLeft k ((ellX k) ^ 2)) +
          (LinearMap.mulLeft k (ellX k)).comp
            ((diffOpCommutator k (EllRing k) (ellX k) T).comp (LinearMap.mulLeft k (ellX k))) +
          (LinearMap.mulLeft k ((ellX k) ^ 2)).comp (diffOpCommutator k (EllRing k) (ellX k) T) := by
        have hx3 : (ellX k) ^ 3 = ellX k * ((ellX k) * (ellX k)) := by ring
        rw [hx3, diffOpCommutator_mul_arg, diffOpCommutator_mul_arg, LinearMap.comp_add]
        exact LinearMap.ext fun f => by simp [sq]; ring
      have hcomm_sub : diffOpCommutator k (EllRing k) ((ellY k) ^ 2 - ((ellX k) ^ 3 - ellX k)) T =
          diffOpCommutator k (EllRing k) ((ellY k) ^ 2) T -
          (diffOpCommutator k (EllRing k) ((ellX k) ^ 3) T -
            diffOpCommutator k (EllRing k) (ellX k) T) :=
        LinearMap.ext fun f => by
          simp only [diffOpCommutator, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
            smul_eq_mul, sub_mul, map_sub]
          ring
      rw [hcomm_sub, sub_eq_zero] at hrel
      have hEq := congrArg (fun S => iterComm (ellX k) n S 1) hrel
      rw [hcomm_y2, hcomm_x3] at hEq
      have hLHS : iterComm (ellX k) n
          ((diffOpCommutator k (EllRing k) (ellY k) T).comp (LinearMap.mulLeft k (ellY k)) +
            (LinearMap.mulLeft k (ellY k)).comp (diffOpCommutator k (EllRing k) (ellY k) T)) 1 =
          (n.factorial : EllRing k) * (((2 : k) • ellY k) * bn) * (ellDeriv k (ellX k)) ^ n := by
        rw [iterComm_add, iterComm_comp_mulLeft, iterComm_mulLeft, hb, iterComm_sum_deriv]
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          Algebra.smul_def, map_ofNat]
        ring
      have hRHS : iterComm (ellX k) n
          (((diffOpCommutator k (EllRing k) (ellX k) T).comp (LinearMap.mulLeft k ((ellX k) ^ 2)) +
            (LinearMap.mulLeft k (ellX k)).comp
              ((diffOpCommutator k (EllRing k) (ellX k) T).comp (LinearMap.mulLeft k (ellX k))) +
            (LinearMap.mulLeft k ((ellX k) ^ 2)).comp (diffOpCommutator k (EllRing k) (ellX k) T)) -
            diffOpCommutator k (EllRing k) (ellX k) T) 1 =
          (n.factorial : EllRing k) * (((3 : k) • (ellX k) ^ 2 - 1) * an) *
            (ellDeriv k (ellX k)) ^ n := by
        have hsub_add :
            ((diffOpCommutator k (EllRing k) (ellX k) T).comp (LinearMap.mulLeft k ((ellX k) ^ 2)) +
              (LinearMap.mulLeft k (ellX k)).comp
                ((diffOpCommutator k (EllRing k) (ellX k) T).comp (LinearMap.mulLeft k (ellX k))) +
              (LinearMap.mulLeft k ((ellX k) ^ 2)).comp (diffOpCommutator k (EllRing k) (ellX k) T)) -
              diffOpCommutator k (EllRing k) (ellX k) T =
            ((diffOpCommutator k (EllRing k) (ellX k) T).comp (LinearMap.mulLeft k ((ellX k) ^ 2)) +
              (LinearMap.mulLeft k (ellX k)).comp
                ((diffOpCommutator k (EllRing k) (ellX k) T).comp (LinearMap.mulLeft k (ellX k))) +
              (LinearMap.mulLeft k ((ellX k) ^ 2)).comp (diffOpCommutator k (EllRing k) (ellX k) T)) +
              (-diffOpCommutator k (EllRing k) (ellX k) T) := sub_eq_add_neg _ _
        rw [hsub_add, iterComm_add, iterComm_add, iterComm_add, iterComm_neg,
          iterComm_comp_mulLeft, iterComm_mulLeft, iterComm_comp_mulLeft, iterComm_mulLeft,
          ha, iterComm_sum_deriv]
        simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, Algebra.smul_def, map_ofNat]
        ring
      rw [hLHS, hRHS] at hEq
      have hfac_ne : (n.factorial : EllRing k) ≠ 0 := by
        have : (n.factorial : EllRing k) = algebraMap k (EllRing k) (n.factorial : k) := by simp
        rw [this]
        exact ellRing_algebraMap_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      have hdx_ne : (ellDeriv k (ellX k)) ^ n ≠ 0 := by
        rw [ellDeriv_ellX]
        refine pow_ne_zero n ?_
        rw [Algebra.smul_def]
        exact mul_ne_zero (ellRing_algebraMap_ne_zero (by norm_num : (2 : k) ≠ 0)) ellY_ne_zero
      exact mul_left_cancel₀ hfac_ne (mul_right_cancel₀ hdx_ne hEq)
    let invN : k := ((n + 1 : ℕ) : k)⁻¹
    let ctop : EllRing k :=
      invN • ((-(9 / 4 : k) • (ellX k * ellY k)) * an + ((3 / 2 : k) • (ellX k) ^ 2 - 1) * bn)
    have hn1_ne : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hctop_x : (((n + 1 : ℕ) : EllRing k) * ellDeriv k (ellX k)) * ctop = an := by
      rw [ellDeriv_ellX]
      have hbez := congrArg (· * an) (ellBezout k)
      rw [one_mul, add_mul] at hbez
      calc
        (((n + 1 : ℕ) : EllRing k) * ((2 : k) • ellY k)) * ctop
          = (algebraMap k (EllRing k) ((n + 1 : ℕ) : k) * algebraMap k (EllRing k) invN) *
            (((2 : k) • ellY k) * (-(9 / 4 : k) • (ellX k * ellY k)) * an +
              (((2 : k) • ellY k) * bn) * ((3 / 2 : k) • (ellX k) ^ 2 - 1)) := by
            simp only [ctop, Algebra.smul_def, map_natCast]; ring
        _ = 1 * (((2 : k) • ellY k) * (-(9 / 4 : k) • (ellX k * ellY k)) * an +
              ((3 : k) • (ellX k) ^ 2 - 1) * ((3 / 2 : k) • (ellX k) ^ 2 - 1) * an) := by
            rw [← map_mul, mul_inv_cancel₀ hn1_ne, map_one, hcompat]; ring
        _ = an := by rw [one_mul, hbez]
    have hctop_y : (((n + 1 : ℕ) : EllRing k) * ellDeriv k (ellY k)) * ctop = bn := by
      rw [ellDeriv_ellY]
      have hbez := congrArg (· * bn) (ellBezout k)
      rw [one_mul, add_mul] at hbez
      calc
        (((n + 1 : ℕ) : EllRing k) * ((3 : k) • (ellX k) ^ 2 - 1)) * ctop
          = (algebraMap k (EllRing k) ((n + 1 : ℕ) : k) * algebraMap k (EllRing k) invN) *
            ((-(9 / 4 : k) • (ellX k * ellY k)) * (((3 : k) • (ellX k) ^ 2 - 1) * an) +
              ((3 : k) • (ellX k) ^ 2 - 1) * ((3 / 2 : k) • (ellX k) ^ 2 - 1) * bn) := by
            simp only [ctop, Algebra.smul_def, map_natCast]; ring
        _ = 1 * (((2 : k) • ellY k) * (-(9 / 4 : k) • (ellX k * ellY k)) * bn +
              ((3 : k) • (ellX k) ^ 2 - 1) * ((3 / 2 : k) • (ellX k) ^ 2 - 1) * bn) := by
            rw [← map_mul, mul_inv_cancel₀ hn1_ne, map_one, ← hcompat]; ring
        _ = bn := by rw [one_mul, hbez]
    let T' : EllRing k →ₗ[k] EllRing k :=
      T - (LinearMap.mulLeft k ctop).comp ((ellDeriv k).toLinearMap ^ (n + 1))
    have hT'_le : IsDiffOp k (EllRing k) n T' := by
      have hcomm_sub_top : ∀ u : EllRing k,
          diffOpCommutator k (EllRing k) u T' =
            diffOpCommutator k (EllRing k) u T -
            (LinearMap.mulLeft k ctop).comp
              (diffOpCommutator k (EllRing k) u ((ellDeriv k).toLinearMap ^ (n + 1))) := fun u => by
        rw [diffOpCommutator_sub, diffOpCommutator_mulLeft]
      cases n with
      | zero =>
        let Z : Subalgebra k (EllRing k) :=
          { carrier := { f | diffOpCommutator k (EllRing k) f T' = 0 }
            mul_mem' := fun {f₁ f₂} h1 h2 => by
              change diffOpCommutator k (EllRing k) (f₁ * f₂) T' = 0
              rw [diffOpCommutator_mul_arg, h1, h2, LinearMap.zero_comp, LinearMap.comp_zero,
                add_zero]
            one_mem' := LinearMap.ext fun g => by simp [diffOpCommutator]
            add_mem' := fun {f₁ f₂} h1 h2 => LinearMap.ext fun g => by
              have h1g := congrFun (congrArg DFunLike.coe h1) g
              have h2g := congrFun (congrArg DFunLike.coe h2) g
              simp only [diffOpCommutator, LinearMap.coe_mk, AddHom.coe_mk,
                LinearMap.zero_apply, smul_eq_mul] at h1g h2g ⊢
              rw [add_mul, map_add, add_mul]
              linear_combination h1g + h2g
            zero_mem' := LinearMap.ext fun g => by simp [diffOpCommutator]
            algebraMap_mem' := fun c => LinearMap.ext fun g => by
              simp [diffOpCommutator, ← Algebra.smul_def] }
        have hxZ : ellX k ∈ Z := by
          change diffOpCommutator k (EllRing k) (ellX k) T' = 0
          rw [hcomm_sub_top, ha]
          rcases diffOpCommutator_deriv_pow (ellDeriv k) (ellX k) 0 with ⟨R, _, hR0, hcomm⟩
          rw [hcomm, hR0 rfl, add_zero]
          refine LinearMap.ext fun f => ?_
          rw [LinearMap.sub_apply, LinearMap.sum_apply, Fin.sum_univ_one]
          simp only [Fin.val_zero, pow_zero, Module.End.one_eq_id, LinearMap.comp_id,
            LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
          have : ctop * ((((0 + 1 : ℕ) : EllRing k) * ellDeriv k (ellX k)) * f) =
              ((((0 + 1 : ℕ) : EllRing k) * ellDeriv k (ellX k)) * ctop) * f := by ring
          rw [this, hctop_x]
          exact sub_self _
        have hyZ : ellY k ∈ Z := by
          change diffOpCommutator k (EllRing k) (ellY k) T' = 0
          rw [hcomm_sub_top, hb]
          rcases diffOpCommutator_deriv_pow (ellDeriv k) (ellY k) 0 with ⟨R, _, hR0, hcomm⟩
          rw [hcomm, hR0 rfl, add_zero]
          refine LinearMap.ext fun f => ?_
          rw [LinearMap.sub_apply, LinearMap.sum_apply, Fin.sum_univ_one]
          simp only [Fin.val_zero, pow_zero, Module.End.one_eq_id, LinearMap.comp_id,
            LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
          have : ctop * ((((0 + 1 : ℕ) : EllRing k) * ellDeriv k (ellY k)) * f) =
              ((((0 + 1 : ℕ) : EllRing k) * ellDeriv k (ellY k)) * ctop) * f := by ring
          rw [this, hctop_y]
          exact sub_self _
        have hZ_top : Z = ⊤ := ellRing_subalgebra_eq_top Z hxZ hyZ
        intro f g
        have hf : f ∈ Z := by rw [hZ_top]; trivial
        have hfg := congrFun (congrArg DFunLike.coe hf) g
        simp only [diffOpCommutator, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, sub_eq_zero] at hfg
        exact hfg
      | succ m =>
        let Z : Subalgebra k (EllRing k) :=
          { carrier := { f | IsDiffOp k (EllRing k) m (diffOpCommutator k (EllRing k) f T') }
            mul_mem' := fun {f₁ f₂} h1 h2 => by
              change IsDiffOp k (EllRing k) m (diffOpCommutator k (EllRing k) (f₁ * f₂) T')
              rw [diffOpCommutator_mul_arg]
              refine isDiffOp_add ?_ ?_
              · have hm2 : IsDiffOp k (EllRing k) 0 (LinearMap.mulLeft k f₂) :=
                  fun u v => by simp [smul_eq_mul, mul_left_comm]
                simpa [Nat.add_zero] using isDiffOp_comp h1 hm2
              · have hm1 : IsDiffOp k (EllRing k) 0 (LinearMap.mulLeft k f₁) :=
                  fun u v => by simp [smul_eq_mul, mul_left_comm]
                simpa [Nat.zero_add] using isDiffOp_comp hm1 h2
            one_mem' := by
              change IsDiffOp k (EllRing k) m (diffOpCommutator k (EllRing k) 1 T')
              have h0 : diffOpCommutator k (EllRing k) 1 T' = 0 :=
                LinearMap.ext fun g => by simp [diffOpCommutator]
              rw [h0]; exact isDiffOp_zero_op m
            add_mem' := fun {f₁ f₂} h1 h2 => by
              change IsDiffOp k (EllRing k) m (diffOpCommutator k (EllRing k) (f₁ + f₂) T')
              have hadd : diffOpCommutator k (EllRing k) (f₁ + f₂) T' =
                  diffOpCommutator k (EllRing k) f₁ T' + diffOpCommutator k (EllRing k) f₂ T' :=
                LinearMap.ext fun g => by
                  change T' ((f₁ + f₂) * g) - (f₁ + f₂) * T' g =
                    (T' (f₁ * g) - f₁ * T' g) + (T' (f₂ * g) - f₂ * T' g)
                  rw [add_mul, map_add, add_mul]
                  ring
              rw [hadd]; exact isDiffOp_add h1 h2
            zero_mem' := by
              change IsDiffOp k (EllRing k) m (diffOpCommutator k (EllRing k) 0 T')
              have h0 : diffOpCommutator k (EllRing k) 0 T' = 0 :=
                LinearMap.ext fun g => by simp [diffOpCommutator]
              rw [h0]; exact isDiffOp_zero_op m
            algebraMap_mem' := fun c => by
              change IsDiffOp k (EllRing k) m
                (diffOpCommutator k (EllRing k) (algebraMap k (EllRing k) c) T')
              have h0 : diffOpCommutator k (EllRing k) (algebraMap k (EllRing k) c) T' = 0 :=
                LinearMap.ext fun g => by simp [diffOpCommutator, ← Algebra.smul_def]
              rw [h0]; exact isDiffOp_zero_op m }
        have hxZ : ellX k ∈ Z := ellDiffOp_cancel_top m (ellX k) ctop T a ha hctop_x
        have hyZ : ellY k ∈ Z := ellDiffOp_cancel_top m (ellY k) ctop T b hb hctop_y
        have hZ_top : Z = ⊤ := ellRing_subalgebra_eq_top Z hxZ hyZ
        intro f
        have hf : f ∈ Z := by rw [hZ_top]; trivial
        exact hf
    rcases ih T' hT'_le with ⟨c', hc'⟩
    refine ⟨Fin.snoc c' ctop, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [← hc']
    exact (sub_add_cancel _ _).symm

/-! ### Extension of `ellDeriv` to `EllOverlap k` and Vanishing of `D(O_C(2∞), O_C)` -/

private noncomputable def ellDerivOverlapRaw (k : Type) [Field k]
    (a : EllRing k) (s : Submonoid.powers (ellY k)) : EllOverlap k :=
  let ι := algebraMap (EllRing k) (EllOverlap k)
  (ι (ellDeriv k a) * ι s.1 - ι a * ι (ellDeriv k s.1)) *
    (IsLocalization.mk' (EllOverlap k) 1 s) ^ 2

private theorem ellOverlap_unit (k : Type) [Field k] (s : Submonoid.powers (ellY k)) :
    algebraMap (EllRing k) (EllOverlap k) s.1 * IsLocalization.mk' (EllOverlap k) 1 s = 1 := by
  have h := IsLocalization.mk'_spec' (EllOverlap k) (1 : EllRing k) s
  rw [map_one] at h
  exact h

private theorem ellDerivOverlap_wd (k : Type) [Field k]
    {a₁ a₂ : EllRing k} {s₁ s₂ : Submonoid.powers (ellY k)}
    (hr : Localization.r (Submonoid.powers (ellY k)) (a₁, s₁) (a₂, s₂)) :
    ellDerivOverlapRaw k a₁ s₁ = ellDerivOverlapRaw k a₂ s₂ := by
  let ι := algebraMap (EllRing k) (EllOverlap k)
  rcases Localization.r_iff_exists.mp hr with ⟨t, ht⟩
  have h1 := congrArg (ellDeriv k) ht
  simp only [Derivation.leibniz, smul_eq_mul] at h1
  have hι : ι (t.1 * (s₂.1 * a₁)) = ι (t.1 * (s₁.1 * a₂)) := congrArg ι ht
  have hι1 := congrArg ι h1
  simp only [map_add, map_mul] at hι hι1
  have hu1 : ι s₁.1 * IsLocalization.mk' (EllOverlap k) 1 s₁ = 1 := ellOverlap_unit k s₁
  have hu2 : ι s₂.1 * IsLocalization.mk' (EllOverlap k) 1 s₂ = 1 := ellOverlap_unit k s₂
  have hut : ι t.1 * IsLocalization.mk' (EllOverlap k) 1 t = 1 := ellOverlap_unit k t
  unfold ellDerivOverlapRaw
  set m1 := IsLocalization.mk' (EllOverlap k) 1 s₁
  set m2 := IsLocalization.mk' (EllOverlap k) 1 s₂
  set mt := IsLocalization.mk' (EllOverlap k) 1 t
  have hzero : ι t.1 * (ι s₁.1) ^ 2 * (ι s₂.1) ^ 2 *
      ((ι (ellDeriv k a₁) * ι s₁.1 - ι a₁ * ι (ellDeriv k s₁.1)) * m1 ^ 2 -
       (ι (ellDeriv k a₂) * ι s₂.1 - ι a₂ * ι (ellDeriv k s₂.1)) * m2 ^ 2) = 0 := by
    have h1' : (ι s₁.1) ^ 2 * m1 ^ 2 = 1 := by rw [← mul_pow, hu1, one_pow]
    have h2' : (ι s₂.1) ^ 2 * m2 ^ 2 = 1 := by rw [← mul_pow, hu2, one_pow]
    calc
      ι t.1 * (ι s₁.1) ^ 2 * (ι s₂.1) ^ 2 *
          ((ι (ellDeriv k a₁) * ι s₁.1 - ι a₁ * ι (ellDeriv k s₁.1)) * m1 ^ 2 -
           (ι (ellDeriv k a₂) * ι s₂.1 - ι a₂ * ι (ellDeriv k s₂.1)) * m2 ^ 2)
        = ι t.1 * (ι s₂.1) ^ 2 * (ι (ellDeriv k a₁) * ι s₁.1 - ι a₁ * ι (ellDeriv k s₁.1)) *
            ((ι s₁.1) ^ 2 * m1 ^ 2) -
          ι t.1 * (ι s₁.1) ^ 2 * (ι (ellDeriv k a₂) * ι s₂.1 - ι a₂ * ι (ellDeriv k s₂.1)) *
            ((ι s₂.1) ^ 2 * m2 ^ 2) := by ring
      _ = ι t.1 * (ι s₂.1) ^ 2 * (ι (ellDeriv k a₁) * ι s₁.1 - ι a₁ * ι (ellDeriv k s₁.1)) -
          ι t.1 * (ι s₁.1) ^ 2 * (ι (ellDeriv k a₂) * ι s₂.1 - ι a₂ * ι (ellDeriv k s₂.1)) := by
            rw [h1', h2', mul_one, mul_one]
      _ = 0 := by
            have hsub_ι : ι s₂.1 * ι a₁ - ι s₁.1 * ι a₂ = 0 := by
              have h0 : ι t.1 * (ι s₂.1 * ι a₁ - ι s₁.1 * ι a₂) = 0 := by linear_combination hι
              have hmul := congrArg (mt * ·) h0
              rw [mul_zero, ← mul_assoc, mul_comm mt, hut, one_mul] at hmul
              exact hmul
            linear_combination
              ι s₁.1 * ι s₂.1 * hι1 -
              (ι s₁.1 * ι (ellDeriv k s₂.1) + ι s₂.1 * ι (ellDeriv k s₁.1)) * hι -
              ι s₁.1 * ι s₂.1 * ι (ellDeriv k t.1) * hsub_ι
  have hmul_inv := congrArg (· * (mt * m1 ^ 2 * m2 ^ 2)) hzero
  rw [zero_mul] at hmul_inv
  have hcancel : ι t.1 * (ι s₁.1) ^ 2 * (ι s₂.1) ^ 2 * (mt * m1 ^ 2 * m2 ^ 2) = 1 := by
    calc
      ι t.1 * (ι s₁.1) ^ 2 * (ι s₂.1) ^ 2 * (mt * m1 ^ 2 * m2 ^ 2)
        = (ι t.1 * mt) * (ι s₁.1 * m1) ^ 2 * (ι s₂.1 * m2) ^ 2 := by rw [mul_pow, mul_pow]; ring
      _ = 1 := by rw [hut, hu1, hu2]; ring
  have hsub0 : (ι (ellDeriv k a₁) * ι s₁.1 - ι a₁ * ι (ellDeriv k s₁.1)) * m1 ^ 2 -
      (ι (ellDeriv k a₂) * ι s₂.1 - ι a₂ * ι (ellDeriv k s₂.1)) * m2 ^ 2 = 0 := by
    calc
      _ = 1 * _ := (one_mul _).symm
      _ = (ι t.1 * (ι s₁.1) ^ 2 * (ι s₂.1) ^ 2 * (mt * m1 ^ 2 * m2 ^ 2)) * _ := by rw [hcancel]
      _ = ι t.1 * (ι s₁.1) ^ 2 * (ι s₂.1) ^ 2 * _ * (mt * m1 ^ 2 * m2 ^ 2) := by ring
      _ = 0 := hmul_inv
  exact sub_eq_zero.mp hsub0

private noncomputable def ellDerivOverlapFun (k : Type) [Field k] (x : EllOverlap k) :
    EllOverlap k :=
  Localization.liftOn x (ellDerivOverlapRaw k) (fun hr => ellDerivOverlap_wd k hr)

private theorem ellDerivOverlapFun_mk (k : Type) [Field k]
    (a : EllRing k) (s : Submonoid.powers (ellY k)) :
    ellDerivOverlapFun k (Localization.mk a s) = ellDerivOverlapRaw k a s :=
  Localization.liftOn_mk (ellDerivOverlapRaw k) (fun hr => ellDerivOverlap_wd k hr) a s

private theorem ellDeriv_add_alg {R : Type*} [CommRing R]
    (A₁ A₂ S₁ S₂ D₁ D₂ E₁ E₂ m1 m2 : R) (h1 : S₁ * m1 = 1) (h2 : S₂ * m2 = 1) :
    ((S₁ * D₂ + A₂ * E₁ + (S₂ * D₁ + A₁ * E₂)) * (S₁ * S₂) -
      (S₁ * A₂ + S₂ * A₁) * (S₁ * E₂ + S₂ * E₁)) * (m1 * m2) ^ 2 =
    (D₁ * S₁ - A₁ * E₁) * m1 ^ 2 + (D₂ * S₂ - A₂ * E₂) * m2 ^ 2 := by
  calc
    ((S₁ * D₂ + A₂ * E₁ + (S₂ * D₁ + A₁ * E₂)) * (S₁ * S₂) -
      (S₁ * A₂ + S₂ * A₁) * (S₁ * E₂ + S₂ * E₁)) * (m1 * m2) ^ 2
      = (D₁ * S₁ - A₁ * E₁) * m1 ^ 2 * (S₂ * m2) ^ 2 +
        (D₂ * S₂ - A₂ * E₂) * m2 ^ 2 * (S₁ * m1) ^ 2 := by ring
    _ = (D₁ * S₁ - A₁ * E₁) * m1 ^ 2 + (D₂ * S₂ - A₂ * E₂) * m2 ^ 2 := by
        rw [h1, h2]; ring

private theorem ellDerivOverlapFun_add (k : Type) [Field k] (x y : EllOverlap k) :
    ellDerivOverlapFun k (x + y) = ellDerivOverlapFun k x + ellDerivOverlapFun k y := by
  refine Localization.induction_on₂ x y fun p q => ?_
  rcases p with ⟨a₁, s₁⟩; rcases q with ⟨a₂, s₂⟩
  rw [Localization.add_mk, ellDerivOverlapFun_mk, ellDerivOverlapFun_mk, ellDerivOverlapFun_mk]
  unfold ellDerivOverlapRaw
  have hmk_mul : IsLocalization.mk' (EllOverlap k) 1 (s₁ * s₂) =
      IsLocalization.mk' (EllOverlap k) 1 s₁ * IsLocalization.mk' (EllOverlap k) 1 s₂ := by
    rw [← IsLocalization.mk'_mul, one_mul]
  rw [hmk_mul]
  simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
  exact ellDeriv_add_alg
    (algebraMap (EllRing k) (EllOverlap k) a₁)
    (algebraMap (EllRing k) (EllOverlap k) a₂)
    (algebraMap (EllRing k) (EllOverlap k) s₁.1)
    (algebraMap (EllRing k) (EllOverlap k) s₂.1)
    (algebraMap (EllRing k) (EllOverlap k) (ellDeriv k a₁))
    (algebraMap (EllRing k) (EllOverlap k) (ellDeriv k a₂))
    (algebraMap (EllRing k) (EllOverlap k) (ellDeriv k s₁.1))
    (algebraMap (EllRing k) (EllOverlap k) (ellDeriv k s₂.1))
    (IsLocalization.mk' (EllOverlap k) 1 s₁)
    (IsLocalization.mk' (EllOverlap k) 1 s₂)
    (ellOverlap_unit k s₁) (ellOverlap_unit k s₂)

private theorem ellDerivOverlapFun_smul (k : Type) [Field k] (c : k) (x : EllOverlap k) :
    ellDerivOverlapFun k (c • x) = c • ellDerivOverlapFun k x := by
  let ι := algebraMap (EllRing k) (EllOverlap k)
  refine Localization.induction_on x fun p => ?_
  rcases p with ⟨a, s⟩
  have hsmul : c • Localization.mk a s = Localization.mk (c • a) s := by
    rw [Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply k (EllRing k) (EllOverlap k),
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
  rw [hsmul, ellDerivOverlapFun_mk, ellDerivOverlapFun_mk]
  unfold ellDerivOverlapRaw
  rw [(ellDeriv k).map_smul c a]
  simp only [Algebra.smul_def,
    IsScalarTower.algebraMap_apply k (EllRing k) (EllOverlap k), map_mul]
  ring

private theorem ellDerivOverlapFun_leibniz (k : Type) [Field k] (x y : EllOverlap k) :
    ellDerivOverlapFun k (x * y) = x • ellDerivOverlapFun k y + y • ellDerivOverlapFun k x := by
  let ι := algebraMap (EllRing k) (EllOverlap k)
  refine Localization.induction_on₂ x y fun p q => ?_
  rcases p with ⟨a₁, s₁⟩; rcases q with ⟨a₂, s₂⟩
  rw [Localization.mk_mul, ellDerivOverlapFun_mk, ellDerivOverlapFun_mk, ellDerivOverlapFun_mk]
  unfold ellDerivOverlapRaw
  have hmk_mul : IsLocalization.mk' (EllOverlap k) 1 (s₁ * s₂) =
      IsLocalization.mk' (EllOverlap k) 1 s₁ * IsLocalization.mk' (EllOverlap k) 1 s₂ := by
    rw [← IsLocalization.mk'_mul, one_mul]
  rw [hmk_mul]
  have hmk_eq : ∀ (a : EllRing k) (s : Submonoid.powers (ellY k)),
      Localization.mk a s = ι a * IsLocalization.mk' (EllOverlap k) 1 s := fun a s => by
    rw [Localization.mk_eq_mk',
      ← IsLocalization.mk'_one (M := Submonoid.powers (ellY k)) (EllOverlap k) a,
      ← IsLocalization.mk'_mul, mul_one, one_mul]
  rw [hmk_eq a₁ s₁, hmk_eq a₂ s₂]
  simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
  have hu1 : ι s₁.1 * IsLocalization.mk' (EllOverlap k) 1 s₁ = 1 := ellOverlap_unit k s₁
  have hu2 : ι s₂.1 * IsLocalization.mk' (EllOverlap k) 1 s₂ = 1 := ellOverlap_unit k s₂
  set m1 := IsLocalization.mk' (EllOverlap k) 1 s₁
  set m2 := IsLocalization.mk' (EllOverlap k) 1 s₂
  calc
    ((ι a₁ * ι (ellDeriv k a₂) + ι a₂ * ι (ellDeriv k a₁)) * (ι s₁.1 * ι s₂.1) -
      ι a₁ * ι a₂ * (ι s₁.1 * ι (ellDeriv k s₂.1) + ι s₂.1 * ι (ellDeriv k s₁.1))) *
        (m1 * m2) ^ 2
      = ι a₁ * m1 * ((ι (ellDeriv k a₂) * ι s₂.1 - ι a₂ * ι (ellDeriv k s₂.1)) * m2 ^ 2) *
          (ι s₁.1 * m1) +
        ι a₂ * m2 * ((ι (ellDeriv k a₁) * ι s₁.1 - ι a₁ * ι (ellDeriv k s₁.1)) * m1 ^ 2) *
          (ι s₂.1 * m2) := by rw [mul_pow]; ring
    _ = ι a₁ * m1 * ((ι (ellDeriv k a₂) * ι s₂.1 - ι a₂ * ι (ellDeriv k s₂.1)) * m2 ^ 2) +
        ι a₂ * m2 * ((ι (ellDeriv k a₁) * ι s₁.1 - ι a₁ * ι (ellDeriv k s₁.1)) * m1 ^ 2) := by
          rw [hu1, hu2, mul_one, mul_one]

private noncomputable def ellDerivOverlap (k : Type) [Field k] :
    Derivation k (EllOverlap k) (EllOverlap k) where
  toFun := ellDerivOverlapFun k
  map_add' := ellDerivOverlapFun_add k
  map_smul' := ellDerivOverlapFun_smul k
  map_one_eq_zero' := by
    change ellDerivOverlapFun k 1 = 0
    have h1 : (1 : EllOverlap k) = Localization.mk 1 1 := Localization.mk_one.symm
    rw [h1, ellDerivOverlapFun_mk]
    unfold ellDerivOverlapRaw
    simp
  leibniz' := ellDerivOverlapFun_leibniz k

private theorem ellDerivOverlap_algebraMap (k : Type) [Field k] (a : EllRing k) :
    ellDerivOverlap k (algebraMap (EllRing k) (EllOverlap k) a) =
      algebraMap (EllRing k) (EllOverlap k) (ellDeriv k a) := by
  rw [← Localization.mk_one_eq_algebraMap]
  change ellDerivOverlapFun k (Localization.mk a 1) = _
  rw [ellDerivOverlapFun_mk]
  unfold ellDerivOverlapRaw
  simp [IsLocalization.mk'_one]

private theorem ellDerivOverlap_pow_algebraMap (k : Type) [Field k] (j : ℕ) (a : EllRing k) :
    ((ellDerivOverlap k).toLinearMap ^ j) (algebraMap (EllRing k) (EllOverlap k) a) =
      algebraMap (EllRing k) (EllOverlap k) (((ellDeriv k).toLinearMap ^ j) a) := by
  induction j with
  | zero => simp [Module.End.one_eq_id]
  | succ j ih =>
    rw [pow_succ' (ellDerivOverlap k).toLinearMap j, Module.End.mul_eq_comp, LinearMap.comp_apply,
      ih, pow_succ' (ellDeriv k).toLinearMap j, Module.End.mul_eq_comp, LinearMap.comp_apply]
    exact ellDerivOverlap_algebraMap k _

private theorem ellDerivOverlap_u (k : Type) [Field k] :
    ellDerivOverlap k
      (algebraMap (EllRing k) (EllOverlap k) (ellX k) * IsLocalization.Away.invSelf (ellY k)) =
    - algebraMap (EllRing k) (EllOverlap k) ((ellX k) ^ 3 + ellX k) *
      (IsLocalization.Away.invSelf (ellY k)) ^ 2 := by
  let ι := algebraMap (EllRing k) (EllOverlap k)
  let invY : EllOverlap k := IsLocalization.Away.invSelf (ellY k)
  have hmulY : ι (ellY k) * invY = 1 := IsLocalization.Away.mul_invSelf (S := EllOverlap k) (ellY k)
  have hd_invY : ellDerivOverlap k invY =
      - ι (ellDeriv k (ellY k)) * invY ^ 2 := by
    have h0 := congrArg (ellDerivOverlap k) hmulY
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, ellDerivOverlap_algebraMap, smul_eq_mul, smul_eq_mul] at h0
    have h1 := congrArg (· * invY) h0
    rw [zero_mul, add_mul] at h1
    have h2 : ι (ellY k) * ellDerivOverlap k invY * invY = ellDerivOverlap k invY := by
      calc
        ι (ellY k) * ellDerivOverlap k invY * invY
          = (ι (ellY k) * invY) * ellDerivOverlap k invY := by ring
        _ = ellDerivOverlap k invY := by rw [hmulY, one_mul]
    rw [h2] at h1
    have h3 : ellDerivOverlap k invY = - (invY * ι (ellDeriv k (ellY k)) * invY) :=
      eq_neg_of_add_eq_zero_left h1
    rw [h3]; ring
  rw [Derivation.leibniz, ellDerivOverlap_algebraMap, hd_invY, ellDeriv_ellX, ellDeriv_ellY]
  simp only [smul_eq_mul, map_sub, map_mul, map_pow, map_one, map_add, Algebra.smul_def,
    map_ofNat]
  have hsq : ι (ellY k) ^ 2 = ι (ellX k) ^ 3 - ι (ellX k) := by
    have := congrArg ι (ellY_sq k)
    simpa [map_pow, map_sub] using this
  calc
    ι (ellX k) * (-(3 * ι (ellX k) ^ 2 - 1) * invY ^ 2) +
        invY * (2 * ι (ellY k))
      = ι (ellX k) * (-(3 * ι (ellX k) ^ 2 - 1) * invY ^ 2) +
        invY * (2 * ι (ellY k)) * (ι (ellY k) * invY) := by rw [hmulY, mul_one]
    _ = (2 * ι (ellY k) ^ 2 - ι (ellX k) * (3 * ι (ellX k) ^ 2 - 1)) * invY ^ 2 := by ring
    _ = (2 * (ι (ellX k) ^ 3 - ι (ellX k)) - ι (ellX k) * (3 * ι (ellX k) ^ 2 - 1)) * invY ^ 2 := by
          rw [hsq]
    _ = -(ι (ellX k) ^ 3 + ι (ellX k)) * invY ^ 2 := by ring

private theorem ellOverlap_diffOp_eq_zero_of_vanish_on_ring {k : Type} [Field k] :
    ∀ (n : ℕ) (S : EllOverlap k →ₗ[k] EllOverlap k),
      IsDiffOp k (EllOverlap k) n S →
      (∀ f : EllRing k, S (algebraMap (EllRing k) (EllOverlap k) f) = 0) →
      S = 0 := by
  intro n
  induction n with
  | zero =>
    intro S hS hvan
    refine LinearMap.ext fun x => ?_
    refine Localization.induction_on x fun p => ?_
    rcases p with ⟨a, s⟩
    have hmk : Localization.mk a s =
        IsLocalization.mk' (EllOverlap k) 1 s * algebraMap (EllRing k) (EllOverlap k) a := by
      rw [Localization.mk_eq_mk',
        ← IsLocalization.mk'_one (M := Submonoid.powers (ellY k)) (EllOverlap k) a,
        ← IsLocalization.mk'_mul, one_mul, mul_one]
    rw [hmk, ← smul_eq_mul, hS, hvan a, smul_zero]; rfl
  | succ n ih =>
    intro S hS hvan
    refine LinearMap.ext fun x => ?_
    refine Localization.induction_on x fun p => ?_
    rcases p with ⟨a, s⟩
    let s₀₁ := algebraMap (EllRing k) (EllOverlap k) s.1
    have hcomm_van : ∀ f : EllRing k,
        diffOpCommutator k (EllOverlap k) s₀₁ S (algebraMap (EllRing k) (EllOverlap k) f) = 0 := by
      intro f
      simp only [diffOpCommutator, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, s₀₁, ← map_mul,
        hvan, mul_zero, sub_self]
    have hcomm0 : diffOpCommutator k (EllOverlap k) s₀₁ S = 0 :=
      ih _ (hS s₀₁) hcomm_van
    have hmul_mk : s₀₁ * Localization.mk a s = algebraMap (EllRing k) (EllOverlap k) a := by
      rw [Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec' (EllOverlap k) a s
    have h1 := congrFun (congrArg DFunLike.coe hcomm0) (Localization.mk a s)
    simp only [diffOpCommutator, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, hmul_mk, hvan a,
      zero_sub, neg_eq_zero, LinearMap.zero_apply] at h1
    have hunit : s₀₁ * IsLocalization.mk' (EllOverlap k) 1 s = 1 := by
      have h := IsLocalization.mk'_spec' (EllOverlap k) (1 : EllRing k) s
      rw [map_one] at h
      exact h
    calc
      S (Localization.mk a s)
        = (IsLocalization.mk' (EllOverlap k) 1 s * s₀₁) * S (Localization.mk a s) := by
            rw [mul_comm (IsLocalization.mk' (EllOverlap k) 1 s) s₀₁, hunit, one_mul]
      _ = IsLocalization.mk' (EllOverlap k) 1 s * (s₀₁ * S (Localization.mk a s)) := by ring
      _ = 0 := by rw [h1, mul_zero]

private theorem part2_elliptic_counterexample (k : Type) [Field k] [CharZero k] :
    Module.Finite k (ellGlobalSectionsE k) ∧
    Module.finrank k (ellGlobalSectionsE k) = 2 ∧
    Module.finrank k (ellGlobalSectionsF k) = 1 ∧
    (∀ T : EllOverlap k →ₗ[k] EllOverlap k, IsEllGlobalDiffOp k T → T = 0) ∧
    (∃ L : ellGlobalSectionsE k →ₗ[k] ellGlobalSectionsF k,
      ∀ T : EllOverlap k →ₗ[k] EllOverlap k, IsEllGlobalDiffOp k T →
        ∃ m : ellGlobalSectionsE k, T m.1 ≠ (L m).1) := by
  have := ellRing_isDomain k
  rcases ellGlobalSections_finranks k with ⟨hE_fin, hE_rank, hF_rank⟩
  have hvanish : ∀ T : EllOverlap k →ₗ[k] EllOverlap k, IsEllGlobalDiffOp k T → T = 0 := by
    intro T ⟨⟨n, hTn⟩, hT0, hT1⟩
    have hT0_ex : ∀ f : EllRing k, ∃ g : EllRing k,
        algebraMap (EllRing k) (EllOverlap k) g =
          T (algebraMap (EllRing k) (EllOverlap k) f) := fun f => hT0 _ ⟨f, rfl⟩
    choose T0fun hT0fun using hT0_ex
    let T₀ : EllRing k →ₗ[k] EllRing k :=
      { toFun := T0fun
        map_add' := fun f₁ f₂ => algebraMap_ellOverlap_injective k (by
          rw [map_add, hT0fun, hT0fun, hT0fun, map_add, map_add])
        map_smul' := fun c f => algebraMap_ellOverlap_injective k (by
          simp only [RingHom.id_apply, hT0fun, Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply k (EllRing k) (EllOverlap k)]
          rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]) }
    have hT₀_diff : IsDiffOp k (EllRing k) n T₀ := by
      suffices ∀ (m : ℕ) (S : EllOverlap k →ₗ[k] EllOverlap k) (S₀ : EllRing k →ₗ[k] EllRing k),
          (∀ f, algebraMap (EllRing k) (EllOverlap k) (S₀ f) =
            S (algebraMap (EllRing k) (EllOverlap k) f)) →
          IsDiffOp k (EllOverlap k) m S → IsDiffOp k (EllRing k) m S₀ from
        this n T T₀ hT0fun hTn
      intro m
      induction m with
      | zero =>
        intro S S₀ hS₀ hSm a f
        apply algebraMap_ellOverlap_injective k
        simp only [smul_eq_mul, hS₀, map_mul]
        have := hSm (algebraMap (EllRing k) (EllOverlap k) a)
          (algebraMap (EllRing k) (EllOverlap k) f)
        simpa [smul_eq_mul] using this
      | succ m ihm =>
        intro S S₀ hS₀ hSm a
        refine ihm (diffOpCommutator k (EllOverlap k) (algebraMap (EllRing k) (EllOverlap k) a) S)
          (diffOpCommutator k (EllRing k) a S₀) (fun f => ?_) (hSm _)
        simp only [diffOpCommutator, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_sub,
          map_mul, hS₀]
    rcases ellDiffOp_repr n T₀ hT₀_diff with ⟨c, hc⟩
    have hT_eq : T = ∑ j : Fin (n + 1),
        (LinearMap.mulLeft k (algebraMap (EllRing k) (EllOverlap k) (c j))).comp
          ((ellDerivOverlap k).toLinearMap ^ j.1) := by
      let S := T - ∑ j : Fin (n + 1),
        (LinearMap.mulLeft k (algebraMap (EllRing k) (EllOverlap k) (c j))).comp
          ((ellDerivOverlap k).toLinearMap ^ j.1)
      have hS_diff : IsDiffOp k (EllOverlap k) n S := by
        refine isDiffOp_sub hTn (isDiffOp_finset_sum Finset.univ _ fun j _ => ?_)
        have hmul : IsDiffOp k (EllOverlap k) 0
            (LinearMap.mulLeft k (algebraMap (EllRing k) (EllOverlap k) (c j))) :=
          fun u v => by simp [smul_eq_mul, mul_left_comm]
        have hpow : IsDiffOp k (EllOverlap k) j.1 ((ellDerivOverlap k).toLinearMap ^ j.1) := by
          simpa [mul_one] using isDiffOp_pow (isDiffOp_derivation (ellDerivOverlap k)) j.1
        have hcomp := isDiffOp_comp hmul hpow
        rw [Nat.zero_add] at hcomp
        exact isDiffOp_mono (Nat.le_of_lt_succ j.2) hcomp
      have hS_van : ∀ f : EllRing k, S (algebraMap (EllRing k) (EllOverlap k) f) = 0 := by
        intro f
        simp only [S, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, ellDerivOverlap_pow_algebraMap]
        rw [← hT0fun f]
        have hcf := congrFun (congrArg DFunLike.coe hc) f
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply] at hcf
        change algebraMap (EllRing k) (EllOverlap k) (T₀ f) - _ = 0
        rw [hcf, map_sum]
        simp only [map_mul, sub_self]
      exact sub_eq_zero.mp (ellOverlap_diffOp_eq_zero_of_vanish_on_ring n S hS_diff hS_van)
    let u : EllOverlap k :=
      algebraMap (EllRing k) (EllOverlap k) (ellX k) * IsLocalization.Away.invSelf (ellY k)
    have hu_mem : u ∈ ellChart1 k := Algebra.subset_adjoin (by simp [u])
    have hiter_pres : ∀ (m : ℕ) (S : EllOverlap k →ₗ[k] EllOverlap k),
        (∀ f ∈ ellBundleE1 k, S f ∈ ellChart1 k) →
        ∀ f ∈ ellBundleE1 k, iterComm u m S f ∈ ellChart1 k := by
      intro m
      induction m with
      | zero => intro S hS; exact hS
      | succ m ihm =>
        intro S hS f hf
        change iterComm u m S (u * f) - u * iterComm u m S f ∈ ellChart1 k
        have huf : u * f ∈ ellBundleE1 k := by
          rcases hf with ⟨g, hg, rfl⟩
          exact ⟨u * g, (ellChart1 k).mul_mem hu_mem hg, by simp [LinearMap.mulLeft_apply]; ring⟩
        exact (ellChart1 k).sub_mem (ihm S hS _ huf) ((ellChart1 k).mul_mem hu_mem (ihm S hS f hf))
    suffices ∀ (m : ℕ) (d : Fin (m + 1) → EllRing k),
        (∀ f ∈ ellBundleE1 k,
          (∑ j : Fin (m + 1),
            (LinearMap.mulLeft k (algebraMap (EllRing k) (EllOverlap k) (d j))).comp
              ((ellDerivOverlap k).toLinearMap ^ j.1)) f ∈ ellChart1 k) →
        ∑ j : Fin (m + 1),
          (LinearMap.mulLeft k (algebraMap (EllRing k) (EllOverlap k) (d j))).comp
            ((ellDerivOverlap k).toLinearMap ^ j.1) = 0 by
      rw [hT_eq]
      exact this n c (by simpa [← hT_eq] using hT1)
    intro m
    induction m with
    | zero =>
      intro d hd
      have hx_mem : algebraMap (EllRing k) (EllOverlap k) (ellX k) ∈ ellBundleE1 k :=
        ⟨1, (ellChart1 k).one_mem, by simp⟩
      have hdx := hd _ hx_mem
      rw [LinearMap.sum_apply, Fin.sum_univ_one] at hdx
      simp only [Fin.val_zero, pow_zero, Module.End.one_eq_id, LinearMap.comp_id,
        LinearMap.mulLeft_apply, ← map_mul] at hdx
      rcases ellChart1_subset_nonposPole k _ hdx with ⟨g, r, heq, hgr⟩
      have hmul : d 0 * ellX k * (ellY k) ^ r = g := ellOverlap_eq_mul_invY_pow heq
      have hd0 : d 0 = 0 := by
        by_contra hne
        have hdx_ne := (ellPoleOrder_mul hne (ellX_ne_zero (k := k))).1
        have hy := ellPoleOrder_pow (ellY_ne_zero (k := k)) r
        have htot_ne := (ellPoleOrder_mul hdx_ne hy.1).1
        rw [hmul] at htot_ne
        have hle := hgr.resolve_left htot_ne
        have hdeg := (ellPoleOrder_mul hdx_ne hy.1).2
        rw [hmul, (ellPoleOrder_mul hne (ellX_ne_zero (k := k))).2,
          ellPoleOrder_ellX, hy.2, ellPoleOrder_ellY] at hdeg
        omega
      exact LinearMap.ext fun f => by simp [hd0]
    | succ m ihm =>
      intro d hd
      let S := ∑ j : Fin (m + 2),
        (LinearMap.mulLeft k (algebraMap (EllRing k) (EllOverlap k) (d j))).comp
          ((ellDerivOverlap k).toLinearMap ^ j.1)
      have hx_mem : algebraMap (EllRing k) (EllOverlap k) (ellX k) ∈ ellBundleE1 k :=
        ⟨1, (ellChart1 k).one_mem, by simp⟩
      have hit := hiter_pres (m + 1) S hd _ hx_mem
      rw [show S = _ from rfl, iterComm_sum_deriv] at hit
      dsimp only [u] at hit
      simp only [LinearMap.mulLeft_apply, ellDerivOverlap_u] at hit
      let topElem : EllRing k :=
        (((m + 1).factorial : EllRing k) * d (Fin.last (m + 1))) *
          (-((ellX k) ^ 3 + ellX k)) ^ (m + 1) * ellX k
      have hhit_eq : ((m + 1).factorial : EllOverlap k) *
          algebraMap (EllRing k) (EllOverlap k) (d (Fin.last (m + 1))) *
          (-algebraMap (EllRing k) (EllOverlap k) ((ellX k) ^ 3 + ellX k) *
            (IsLocalization.Away.invSelf (ellY k)) ^ 2) ^ (m + 1) *
          algebraMap (EllRing k) (EllOverlap k) (ellX k) =
          algebraMap (EllRing k) (EllOverlap k) topElem *
            (IsLocalization.Away.invSelf (ellY k)) ^ (2 * (m + 1)) := by
        simp only [topElem, map_mul, map_pow, map_neg, map_add, map_natCast, mul_pow, pow_mul]
        ring
      rw [hhit_eq] at hit
      rcases ellChart1_subset_nonposPole k _ hit with ⟨g, r, heq, hgr⟩
      have hmul : topElem * (ellY k) ^ r = g * (ellY k) ^ (2 * (m + 1)) := by
        have hmulY : algebraMap (EllRing k) (EllOverlap k) (ellY k) *
            IsLocalization.Away.invSelf (S := EllOverlap k) (ellY k) = 1 :=
          IsLocalization.Away.mul_invSelf (S := EllOverlap k) (ellY k)
        apply algebraMap_ellOverlap_injective k
        simp only [map_mul, map_pow]
        have h1 := congrArg (· * (algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ (2 * (m + 1)) *
            algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ r)) heq
        have hc1 : ∀ t : ℕ, (IsLocalization.Away.invSelf (S := EllOverlap k) (ellY k)) ^ t *
            algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ t = 1 := fun t => by
          rw [← mul_pow, mul_comm, hmulY, one_pow]
        calc
          algebraMap (EllRing k) (EllOverlap k) topElem *
              algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ r
            = algebraMap (EllRing k) (EllOverlap k) topElem *
                ((IsLocalization.Away.invSelf (ellY k)) ^ (2 * (m + 1)) *
                  algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ (2 * (m + 1))) *
                algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ r := by rw [hc1, mul_one]
          _ = algebraMap (EllRing k) (EllOverlap k) topElem *
                (IsLocalization.Away.invSelf (ellY k)) ^ (2 * (m + 1)) *
                (algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ (2 * (m + 1)) *
                  algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ r) := by ring
          _ = algebraMap (EllRing k) (EllOverlap k) g *
                (IsLocalization.Away.invSelf (ellY k)) ^ r *
                (algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ (2 * (m + 1)) *
                  algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ r) := h1
          _ = algebraMap (EllRing k) (EllOverlap k) g *
                algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ (2 * (m + 1)) *
                ((IsLocalization.Away.invSelf (ellY k)) ^ r *
                  algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ r) := by ring
          _ = algebraMap (EllRing k) (EllOverlap k) g *
                algebraMap (EllRing k) (EllOverlap k) (ellY k) ^ (2 * (m + 1)) := by
                  rw [hc1, mul_one]
      have hd_top : d (Fin.last (m + 1)) = 0 := by
        by_contra hne
        have hre_x3x : (-((ellX k) ^ 3 + ellX k)).re = -(Polynomial.X ^ 3 + Polynomial.X) := by
          simp [ellX, pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
        have him_x3x : (-((ellX k) ^ 3 + ellX k)).im = 0 := by
          simp [ellX, pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
        have hx3x_ne : -((ellX k) ^ 3 + ellX k) ≠ 0 := by
          intro h
          have := congrArg QuadraticAlgebra.re h
          rw [hre_x3x] at this
          have h3 := congrArg (fun p : Polynomial k => p.coeff 3) this
          simp [Polynomial.coeff_X] at h3
        have hx3x_deg : ellPoleOrder (-((ellX k) ^ 3 + ellX k)) = 6 := by
          unfold ellPoleOrder
          rw [if_neg hx3x_ne, if_pos him_x3x, hre_x3x, Polynomial.natDegree_neg]
          have h1 : (Polynomial.X ^ 3 : Polynomial k).natDegree = 3 := Polynomial.natDegree_X_pow 3
          have h2 : (Polynomial.X : Polynomial k).natDegree = 1 := Polynomial.natDegree_X
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1, h2]; norm_num), h1]
        have hfac_ne : ((m + 1).factorial : EllRing k) ≠ 0 := by
          have : ((m + 1).factorial : EllRing k) =
              algebraMap k (EllRing k) ((m + 1).factorial : k) := by simp
          rw [this]
          exact ellRing_algebraMap_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))
        have hfac_ord : ellPoleOrder ((m + 1).factorial : EllRing k) = 0 :=
          (ellPoleOrder_eq_zero_iff _).mpr ⟨((m + 1).factorial : k), by simp⟩
        have h1 := ellPoleOrder_mul hfac_ne hne
        have h2 := ellPoleOrder_pow hx3x_ne (m + 1)
        have h3 := ellPoleOrder_mul h1.1 h2.1
        have h4 := ellPoleOrder_mul h3.1 (ellX_ne_zero (k := k))
        have hyr := ellPoleOrder_pow (ellY_ne_zero (k := k)) r
        have h5 := ellPoleOrder_mul h4.1 hyr.1
        have hLHS_ne : topElem * (ellY k) ^ r ≠ 0 := h5.1
        rw [hmul] at hLHS_ne
        have hg_ne : g ≠ 0 := fun h => hLHS_ne (by simp [h])
        have hy2 := ellPoleOrder_pow (ellY_ne_zero (k := k)) (2 * (m + 1))
        have hRHS := ellPoleOrder_mul hg_ne hy2.1
        have hdeg_eq : ellPoleOrder (topElem * (ellY k) ^ r) =
            ellPoleOrder (g * (ellY k) ^ (2 * (m + 1))) := congrArg ellPoleOrder hmul
        rw [h5.2, h4.2, h3.2, h1.2, h2.2, hfac_ord, hx3x_deg, ellPoleOrder_ellX, hyr.2,
          ellPoleOrder_ellY, hRHS.2, hy2.2, ellPoleOrder_ellY] at hdeg_eq
        have hgle := hgr.resolve_left hg_ne
        omega
      have hdrop : ∑ j : Fin (m + 2),
          (LinearMap.mulLeft k (algebraMap (EllRing k) (EllOverlap k) (d j))).comp
            ((ellDerivOverlap k).toLinearMap ^ j.1) =
          ∑ j : Fin (m + 1),
            (LinearMap.mulLeft k (algebraMap (EllRing k) (EllOverlap k) (d j.castSucc))).comp
              ((ellDerivOverlap k).toLinearMap ^ j.1) := by
        rw [Fin.sum_univ_castSucc, hd_top, map_zero]
        simp
      rw [hdrop] at hd ⊢
      exact ihm (fun j => d j.castSucc) hd
  refine ⟨hE_fin, hE_rank, hF_rank, hvanish, ?_⟩
  have : Module.Finite k (ellGlobalSectionsF k) := by
    rw [ellGlobalSectionsF_eq k]
    exact Module.Finite.span_of_finite k (Set.finite_singleton _)
  let bE := Module.finBasis k (ellGlobalSectionsE k)
  let bF := Module.finBasis k (ellGlobalSectionsF k)
  have hE0 : 0 < Module.finrank k (ellGlobalSectionsE k) := by omega
  have hF0 : 0 < Module.finrank k (ellGlobalSectionsF k) := by omega
  let e0 : ellGlobalSectionsE k := bE ⟨0, hE0⟩
  let f0 : ellGlobalSectionsF k := bF ⟨0, hF0⟩
  let L : ellGlobalSectionsE k →ₗ[k] ellGlobalSectionsF k :=
    (bE.coord ⟨0, hE0⟩).smulRight f0
  refine ⟨L, fun T hT => ⟨e0, ?_⟩⟩
  rw [hvanish T hT, LinearMap.zero_apply]
  have hLe0 : L e0 = f0 := by
    simp [L, e0]
  rw [hLe0]
  intro h0
  have hf0_ne : f0 ≠ 0 := bF.ne_zero ⟨0, hF0⟩
  exact hf0_ne (Subtype.ext h0.symm)

end Proofs

end OMA.S_mo_255721

theorem OMA.solution : type_of% @OMA.S_mo_255721.main :=
  ⟨OMA.S_mo_255721.part1_affine_density,
   OMA.S_mo_255721.part2_elliptic_counterexample,
   OMA.S_mo_255721.part3_jacobson_density⟩
