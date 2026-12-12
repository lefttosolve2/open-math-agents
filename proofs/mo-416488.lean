import OMAStatements.S_mo_416488

open Polynomial LaurentPolynomial DirectSum OMA.S_mo_416488

private noncomputable def ellipticCohomologyModel (k : Type*) : ℤ → ℕ → Type _
  | 0, 0 => k
  | 0, 1 => k
  | _, _ => PUnit

private noncomputable instance (k : Type*) [Field k] (n : ℤ) (q : ℕ) :
    AddCommGroup (ellipticCohomologyModel k n q) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero =>
      cases q with
      | zero => exact inferInstanceAs (AddCommGroup k)
      | succ q' =>
        cases q' with
        | zero => exact inferInstanceAs (AddCommGroup k)
        | succ _ => exact inferInstanceAs (AddCommGroup PUnit)
    | succ _ => exact inferInstanceAs (AddCommGroup PUnit)
  | negSucc _ => exact inferInstanceAs (AddCommGroup PUnit)

private noncomputable instance (k : Type*) [Field k] (n : ℤ) (q : ℕ) :
    Module k (ellipticCohomologyModel k n q) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero =>
      cases q with
      | zero => exact inferInstanceAs (Module k k)
      | succ q' =>
        cases q' with
        | zero => exact inferInstanceAs (Module k k)
        | succ _ => exact inferInstanceAs (Module k PUnit)
    | succ _ => exact inferInstanceAs (Module k PUnit)
  | negSucc _ => exact inferInstanceAs (Module k PUnit)

private lemma part1 : ∀ (R : Type*) [CommRing R] [Nontrivial R],
    let _ : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
    ¬ Module.Finite R[X] R[T;T⁻¹] ∧
    (∀ φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹], ∃! c : R[T;T⁻¹], ∀ x : R[T;T⁻¹], φ x = x * c) ∧
    (∀ c : R[T;T⁻¹], ∃ φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹], ∀ x : R[T;T⁻¹], φ x = x * c) := by
  intro R _ _
  let _ : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
  refine ⟨?_, ?_, ?_⟩
  · intro hFin
    rcases hFin.fg_top with ⟨s, hs⟩
    let N : ℕ := (s.biUnion fun g => g.coeff.support).sup (fun m => (-m).toNat)
    have hsupport : ∀ g ∈ s, ∀ m : ℤ, m < -(N : ℤ) → g.coeff m = 0 := by
      intro g hg m hm
      by_contra hne
      have hmem : m ∈ s.biUnion fun g => g.coeff.support :=
        Finset.mem_biUnion.mpr ⟨g, hg, Finsupp.mem_support_iff.mpr hne⟩
      have hle : (-m).toNat ≤ N := Finset.le_sup (f := fun m : ℤ => (-m).toNat) hmem
      omega
    have hspan_zero : ∀ x ∈ Submodule.span R[X] (s : Set R[T;T⁻¹]),
        ∀ m : ℤ, m < -(N : ℤ) → x.coeff m = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem g hg => exact hsupport g hg
      | zero => intro m _; simp
      | add x y _ _ hx' hy' =>
        intro m hm
        change (x.coeff + y.coeff) m = 0
        rw [Finsupp.add_apply, hx' m hm, hy' m hm, add_zero]
      | smul p x _ hx' =>
        intro m hm
        change AddMonoidAlgebra.coeff (toLaurent p * x) m = 0
        rw [AddMonoidAlgebra.coeff_mul]
        refine Finset.sum_eq_zero fun a ha => ?_
        refine Finset.sum_eq_zero fun b hb => ?_
        dsimp only
        split_ifs with hab
        · have ha_nonneg : 0 ≤ a := by
            have ha' : a ∈ (toLaurent p).coeff.support := ha
            rw [LaurentPolynomial.support_coeff_toLaurent] at ha'
            rcases Finset.mem_map.mp ha' with ⟨i, _, rfl⟩
            exact Int.natCast_nonneg i
          have hb_lt : b < -(N : ℤ) := by omega
          have hxb : x.coeff b = 0 := hx' b hb_lt
          change (toLaurent p).coeff a * x.coeff b = 0
          rw [hxb, mul_zero]
        · rfl
    have hmem : (T (-(N + 1 : ℤ)) : R[T;T⁻¹]) ∈ Submodule.span R[X] (s : Set R[T;T⁻¹]) := by
      rw [hs]; trivial
    have hzero : (T (-(N + 1 : ℤ)) : R[T;T⁻¹]).coeff (-(N + 1 : ℤ)) = 0 :=
      hspan_zero _ hmem (-(N + 1 : ℤ)) (by omega)
    have hone : (T (-(N + 1 : ℤ)) : R[T;T⁻¹]).coeff (-(N + 1 : ℤ)) = 1 := by
      change (Finsupp.single (-(N + 1 : ℤ)) (1 : R)) (-(N + 1 : ℤ)) = 1
      exact Finsupp.single_eq_same
    rw [hone] at hzero
    exact one_ne_zero hzero
  · intro φ
    refine ⟨φ 1, ?_, ?_⟩
    · intro x
      rcases LaurentPolynomial.exists_T_pow x with ⟨n, p, hp⟩
      have hTn : (Polynomial.toLaurent (Polynomial.X ^ n : R[X]) : R[T;T⁻¹]) = T n := by
        simp [Polynomial.toLaurent_X_pow]
      have h1 : T (n : ℤ) * φ x = T (n : ℤ) * (x * φ 1) := by
        calc T (n : ℤ) * φ x
            = (Polynomial.X ^ n : R[X]) • φ x := by
                change T (n : ℤ) * φ x = Polynomial.toLaurent (Polynomial.X ^ n : R[X]) * φ x
                rw [hTn]
          _ = φ ((Polynomial.X ^ n : R[X]) • x) := (φ.map_smul _ _).symm
          _ = φ (T (n : ℤ) * x) := by
                change φ (Polynomial.toLaurent (Polynomial.X ^ n : R[X]) * x) = _
                rw [hTn]
          _ = φ (x * T (n : ℤ)) := by rw [mul_comm]
          _ = φ (Polynomial.toLaurent p) := by rw [hp]
          _ = φ (p • (1 : R[T;T⁻¹])) := by
                change _ = φ (Polynomial.toLaurent p * 1)
                rw [mul_one]
          _ = p • φ 1 := φ.map_smul p 1
          _ = Polynomial.toLaurent p * φ 1 := rfl
          _ = (x * T (n : ℤ)) * φ 1 := by rw [hp]
          _ = T (n : ℤ) * (x * φ 1) := by ring
      calc φ x = T (-(n : ℤ)) * (T (n : ℤ) * φ x) := by
              rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
        _ = T (-(n : ℤ)) * (T (n : ℤ) * (x * φ 1)) := by rw [h1]
        _ = x * φ 1 := by
              rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
    · intro c hc
      have := hc 1
      simpa using this.symm
  · intro c
    refine ⟨{
      toFun := fun x => x * c
      map_add' := fun x y => add_mul x y c
      map_smul' := fun p x => by
        change (Polynomial.toLaurent p * x) * c = Polynomial.toLaurent p * (x * c)
        exact mul_assoc _ _ _ }, fun _ => rfl⟩

private lemma part2 : ∀ (k : Type*) [Field k] (H : ℤ → ℕ → Type*)
    [∀ n q, AddCommGroup (H n q)] [∀ n q, Module k (H n q)],
    (∀ q, FiniteDimensional k (H 0 q)) →
    (∀ q, 2 ≤ q → Subsingleton (H 0 q)) →
    (∀ n : ℕ, 1 ≤ n → ∀ q, Subsingleton (H (-(n : ℤ)) q)) →
    ∀ q : ℕ,
      Nonempty ((⨁ n : ℕ, H (-(n : ℤ)) q) ≃ₗ[k] H 0 q) ∧
      FiniteDimensional k (⨁ n : ℕ, H (-(n : ℤ)) q) ∧
      (2 ≤ q → Subsingleton (⨁ n : ℕ, H (-(n : ℤ)) q)) := by
  intro k _ H _ _ hH0_fin hH0_van hHneg q
  let e : (⨁ n : ℕ, H (-(n : ℤ)) q) ≃ₗ[k] H 0 q :=
    { toFun := fun x => x 0
      map_add' := fun x y => by simp
      map_smul' := fun c x => DirectSum.smul_apply c x 0
      invFun := DirectSum.of (fun n : ℕ => H (-(n : ℤ)) q) 0
      left_inv := fun x => by
        ext n
        cases n with
        | zero => simp
        | succ m =>
          have : Subsingleton (H (-((m + 1 : ℕ) : ℤ)) q) := hHneg (m + 1) (by omega) q
          exact Subsingleton.elim _ _
      right_inv := fun y => by simp }
  have : FiniteDimensional k (H 0 q) := hH0_fin q
  refine ⟨⟨e⟩, e.symm.finiteDimensional, fun hq => ?_⟩
  have : Subsingleton (H 0 q) := hH0_van q hq
  exact e.injective.subsingleton

theorem OMA.solution : type_of% @OMA.S_mo_416488.main := by
  refine ⟨part1, part2, ?_, ?_⟩
  · -- Part 3: Forward direction
    intro k _ a b P _ _ hP_fin hP_supp m
    refine ⟨?_, ?_, ?_⟩
    · have : Finite (Finset.Icc a b) := Finset.finite_toSet _
      have : ∀ i : Finset.Icc a b, FiniteDimensional k (P i.1 →ₗ[k] P (i.1 + m)) :=
        fun i => LinearMap.finiteDimensional
      exact Module.Finite.pi
    · intro hm
      refine ⟨fun f g => funext fun i => ?_⟩
      have hi : a ≤ i.1 ∧ i.1 ≤ b := Finset.mem_Icc.mp i.2
      have hnot : i.1 + m ∉ Finset.Icc a b := by
        rw [Finset.mem_Icc]
        omega
      have : Subsingleton (P (i.1 + m)) := hP_supp (i.1 + m) hnot
      exact LinearMap.ext fun v => Subsingleton.elim _ _
    · intro hm
      refine ⟨fun f g => funext fun i => ?_⟩
      have hi : a ≤ i.1 ∧ i.1 ≤ b := Finset.mem_Icc.mp i.2
      have hnot : i.1 + m ∉ Finset.Icc a b := by
        rw [Finset.mem_Icc]
        omega
      have : Subsingleton (P (i.1 + m)) := hP_supp (i.1 + m) hnot
      exact LinearMap.ext fun v => Subsingleton.elim _ _
  · -- Part 4: Explicit counterexample over every field k
    intro k _
    dsimp only
    let _ : Algebra (k[X])[X] (k[X])[T;T⁻¹] := polyLaurentAlgebra k[X]
    have h1 := part1 k[X]
    have h2 := part2 k (ellipticCohomologyModel k)
      (fun q => by
        cases q with
        | zero => exact inferInstanceAs (FiniteDimensional k k)
        | succ q' =>
          cases q' with
          | zero => exact inferInstanceAs (FiniteDimensional k k)
          | succ _ => exact inferInstanceAs (FiniteDimensional k PUnit))
      (fun q hq => by
        cases q with
        | zero => omega
        | succ q' =>
          cases q' with
          | zero => omega
          | succ _ => exact inferInstanceAs (Subsingleton PUnit))
      (fun n hn q => by
        cases n with
        | zero => omega
        | succ m => exact inferInstanceAs (Subsingleton PUnit))
    refine ⟨ellipticCohomologyModel k, inferInstance, inferInstance,
      fun q => (h2 q).2.1, fun q hq => (h2 q).2.2 hq, h1.2.1, h1.1⟩
