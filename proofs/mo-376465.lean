import OMAStatements.S_mo_376465

namespace OMA.P_mo_376465

open OMA.S_mo_376465
open scoped nonZeroDivisors

universe u v w

variable {R : Type u} [CommRing R] [IsDomain R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]
variable {A : Type w} [Ring A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]

private theorem clearDenominator (L : Submodule R A)
    (hL : Submodule.span K (L : Set A) = ⊤) (x : A) :
    ∃ r : R⁰, (r : R) • x ∈ L := by
  let f : A →ₗ[R] A := LinearMap.id
  have : IsLocalizedModule R⁰ f := isLocalizedModule_id R⁰ A K
  have he : L.localized' K R⁰ f = ⊤ := by
    rw [Submodule.localized'_eq_span]
    simpa [f] using hL
  have hx : x ∈ L.localized' K R⁰ f := by rw [he]; trivial
  obtain ⟨y, hy, r, hr⟩ := (Submodule.mem_localized' K R⁰ f L x).mp hx
  have h := IsLocalizedModule.mk'_cancel' f y r
  rw [hr] at h
  exact ⟨r, (show (r : R) • x = y from h) ▸ hy⟩

private theorem scalarInjective (K : Type v) [Field K] [Algebra R K]
    [IsFractionRing R K] [Algebra K A] [IsScalarTower R K A] (r : R⁰) : Function.Injective (fun x : A => (r : R) • x) := by
  intro x y h
  change (r : R) • x = (r : R) • y at h
  rw [← IsScalarTower.algebraMap_smul K (r : R) x,
    ← IsScalarTower.algebraMap_smul K (r : R) y] at h
  exact smul_right_injective A
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) r.property) h

private def leftOrder (L : Submodule R A) : Subalgebra R A where
  carrier := { a | ∀ x ∈ L, a * x ∈ L }
  one_mem' x hx := by simpa using hx
  mul_mem' ha hb x hx := by
    rw [mul_assoc]
    exact ha _ (hb _ hx)
  zero_mem' x _ := by simp
  add_mem' ha hb x hx := by
    rw [add_mul]
    exact L.add_mem (ha _ hx) (hb _ hx)
  algebraMap_mem' r x hx := by
    rw [← Algebra.smul_def]
    exact L.smul_mem r hx

private theorem leftOrder_finite [IsNoetherianRing R]
    (L : Submodule R A) (hL : FullLattice K L) :
    (leftOrder L).toSubmodule.FG := by
  obtain ⟨r, hr⟩ := clearDenominator L hL.2 (1 : A)
  let f : (leftOrder L).toSubmodule →ₗ[R] L :=
    { toFun := fun a => ⟨(r : R) • (a : A), by
        have h : (a : A) * ((r : R) • (1 : A)) ∈ L := a.property _ hr
        simpa only [mul_smul_comm, mul_one] using h⟩
      map_add' := fun a b => Subtype.ext (smul_add _ (a : A) (b : A))
      map_smul' := fun s a => Subtype.ext (smul_comm (r : R) s (a : A)) }
  have : Module.Finite R L := Module.Finite.of_fg hL.1
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply scalarInjective (K := K) r
    exact congrArg (fun x : L => (x : A)) h
  exact Module.Finite.iff_fg.mp (Module.Finite.of_injective f hf)

private theorem productLattice (P O : Subalgebra R A) (hP : IsOrder K P) (hO : IsOrder K O) :
    let L := P.toSubmodule * O.toSubmodule
    FullLattice K L ∧ RightStable O L ∧ P ≤ leftOrder L := by
  intro L
  have hsub : P.toSubmodule ≤ L := by
    intro x hx
    have h := Submodule.mul_mem_mul hx (show (1 : A) ∈ O.toSubmodule from O.one_mem)
    simpa only [mul_one] using h
  have hspan : Submodule.span K (L : Set A) = ⊤ :=
    top_unique (hP.2 ▸ Submodule.span_mono hsub)
  have hfg : L.FG := Submodule.FG.mul hP.1 hO.1
  have hOO : O.toSubmodule * O.toSubmodule ≤ O.toSubmodule :=
    Submodule.mul_le.mpr fun a ha b hb => O.mul_mem ha hb
  have hPP : P.toSubmodule * P.toSubmodule ≤ P.toSubmodule :=
    Submodule.mul_le.mpr fun a ha b hb => P.mul_mem ha hb
  refine ⟨⟨hfg, hspan⟩, ?_, ?_⟩
  · intro x hx a ha
    have ht : L * O.toSubmodule ≤ L := by
      change (P.toSubmodule * O.toSubmodule) * O.toSubmodule ≤ _
      rw [mul_assoc]
      exact Submodule.smul_mono le_rfl hOO
    exact ht (Submodule.mul_mem_mul hx ha)
  · intro x hx a ha
    have ht : P.toSubmodule * L ≤ L := by
      change P.toSubmodule * (P.toSubmodule * O.toSubmodule) ≤ _
      rw [← mul_assoc]
      exact Submodule.smul_mono hPP le_rfl
    exact ht (Submodule.mul_mem_mul hx ha)

private theorem multiplier (O : Subalgebra R A) (hO : IsOrder K O)
    (L M : Submodule R A) (hL : FullLattice K L) (hs : RightStable O L)
    (e : L ≃ₗ[R] M)
    (he : ∀ (x : L) (a : O),
      (e ⟨(x : A) * (a : A), hs x x.property a a.property⟩ : A) =
        (e x : A) * (a : A)) :
    ∃ d : A, ∀ x : L, (e x : A) = d * (x : A) := by
  obtain ⟨r, hr⟩ := clearDenominator L hL.2 (1 : A)
  let p : L := ⟨(r : R) • (1 : A), hr⟩
  let c := algebraMap R K (r : R)
  have hc : c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors r.property
  let d : A := c⁻¹ • (e p : A)
  have hd : (r : R) • d = (e p : A) := by
    rw [← IsScalarTower.algebraMap_smul K (r : R)]
    change c • (c⁻¹ • (e p : A)) = _
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  refine ⟨d, fun x => ?_⟩
  obtain ⟨s, hsx⟩ := clearDenominator O.toSubmodule hO.2 (x : A)
  let q : O := ⟨(s : R) • (x : A), hsx⟩
  have hpq :
      (⟨(p : A) * (q : A), hs p p.property q q.property⟩ : L) =
        ((r * s : R⁰) : R) • x := by
    apply Subtype.ext
    change ((r : R) • (1 : A)) * ((s : R) • (x : A)) =
      ((r : R) * (s : R)) • (x : A)
    rw [smul_mul_assoc, one_mul, mul_smul]
  have hm := he p q
  rw [hpq] at hm
  apply scalarInjective (K := K) (r * s)
  calc
    ((r * s : R⁰) : R) • (e x : A) = (e (((r * s : R⁰) : R) • x) : A) := by
      rw [map_smul]
      rfl
    _ = (e p : A) * (q : A) := hm
    _ = ((r * s : R⁰) : R) • (d * (x : A)) := by
      rw [← hd]
      change ((r : R) • d) * ((s : R) • (x : A)) =
        ((r : R) * (s : R)) • (d * (x : A))
      rw [smul_mul_assoc, mul_smul_comm, mul_smul]

private theorem multiplier_unique (L : Submodule R A) (hL : FullLattice K L)
    {a b : A} (h : ∀ x : L, a * (x : A) = b * (x : A)) : a = b := by
  obtain ⟨r, hr⟩ := clearDenominator L hL.2 (1 : A)
  apply scalarInjective (K := K) r
  simpa only [mul_smul_comm, mul_one] using h ⟨(r : R) • (1 : A), hr⟩

private theorem equivalentOrders (O : Subalgebra R A) (hO : IsOrder K O) (L M : Submodule R A)
    (hL : FullLattice K L) (hM : FullLattice K M)
    (hls : RightStable O L) (hms : RightStable O M) (he : RightEquivalent O L M hls) :
    Conjugate (leftOrder L) (leftOrder M) := by
  obtain ⟨e, he⟩ := he
  have hsym (y : M) (a : O) :
      (e.symm ⟨(y : A) * (a : A), hms y y.property a a.property⟩ : A) =
        (e.symm y : A) * (a : A) := by
    have h :
        e.symm ⟨(y : A) * (a : A), hms y y.property a a.property⟩ =
          ⟨(e.symm y : A) * (a : A), hls _ (e.symm y).property a a.property⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Subtype.ext
      simpa only [e.apply_symm_apply] using (he (e.symm y) a).symm
    exact congrArg (fun z : L => (z : A)) h
  obtain ⟨a, ha⟩ := multiplier O hO L M hL hls e he
  obtain ⟨b, hb⟩ := multiplier O hO M L hM hms e.symm hsym
  have hba : b * a = 1 :=
    multiplier_unique L hL fun x => by
      rw [mul_assoc, ← ha, ← hb, e.symm_apply_apply, one_mul]
  have hab : a * b = 1 :=
    multiplier_unique M hM fun y => by
      rw [mul_assoc, ← hb, ← ha, e.apply_symm_apply, one_mul]
  let u : Aˣ := ⟨a, b, hab, hba⟩
  have mapL (x : A) (hx : x ∈ L) : (u : A) * x ∈ M := by
    rw [show (u : A) * x = (e ⟨x, hx⟩ : A) from (ha ⟨x, hx⟩).symm]
    exact (e ⟨x, hx⟩).property
  have mapM (y : A) (hy : y ∈ M) : (↑(u⁻¹) : A) * y ∈ L := by
    rw [show (↑(u⁻¹) : A) * y = (e.symm ⟨y, hy⟩ : A) from (hb ⟨y, hy⟩).symm]
    exact (e.symm ⟨y, hy⟩).property
  refine ⟨u, fun x => ⟨?_, ?_⟩⟩
  · intro hx y hy
    have h := mapL _ (hx _ (mapM y hy))
    simpa only [mul_assoc] using h
  · intro hx y hy
    have h := mapM _ (hx _ (mapL y hy))
    simpa only [mul_assoc, Units.inv_mul_cancel_left] using h

private theorem compareConjugate {P Q T : Subalgebra R A}
    (hP : Conjugate P T) (hQ : Conjugate Q T) : Conjugate P Q := by
  obtain ⟨u, hu⟩ := hP
  obtain ⟨v, hv⟩ := hQ
  refine ⟨v⁻¹ * u, fun x => (hu x).trans ?_⟩
  rw [hv]
  simp only [mul_inv_rev, Units.val_mul, inv_inv, mul_assoc, Units.mul_inv_cancel_left,
    Units.mul_inv, mul_one]

private theorem typeFiniteness [IsNoetherianRing R]
    (JZ : ∀ O : Subalgebra R A, IsOrder K O → JordanZassenhaus K O) :
    ∃ reps : Finset (Subalgebra R A),
      (∀ P ∈ reps, IsMaximalOrder K P) ∧
      ∀ O : Subalgebra R A, IsMaximalOrder K O → ∃ P ∈ reps, Conjugate O P := by
  classical
  by_cases h : ∃ O : Subalgebra R A, IsMaximalOrder K O
  · obtain ⟨O, hO⟩ := h
    obtain ⟨lattices, hlat, hcover⟩ := JZ O hO.1
    let chooseMax (L : Submodule R A) : Subalgebra R A :=
      if h : ∃ P : Subalgebra R A, IsMaximalOrder K P ∧ Conjugate P (leftOrder L)
      then h.choose
      else O
    refine ⟨lattices.image chooseMax, ?_, ?_⟩
    · intro P hP
      obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hP
      unfold chooseMax
      split
      · rename_i h
        exact h.choose_spec.1
      · exact hO
    · intro P hP
      let L := P.toSubmodule * O.toSubmodule
      obtain ⟨hL, hls, hinc⟩ := productLattice P O hP.1 hO.1
      have horder : IsOrder K (leftOrder L) :=
        ⟨leftOrder_finite L hL, top_unique (hP.1.2 ▸ Submodule.span_mono hinc)⟩
      have hid : leftOrder L = P := hP.2 _ horder hinc
      obtain ⟨M, hM, he⟩ := hcover L hL hls
      have hc := equivalentOrders O hO.1 L M hL (hlat M hM).1 hls (hlat M hM).2 he
      rw [hid] at hc
      have hf : ∃ Q : Subalgebra R A, IsMaximalOrder K Q ∧ Conjugate Q (leftOrder M) :=
        ⟨P, hP, hc⟩
      refine ⟨chooseMax M, Finset.mem_image_of_mem _ hM, ?_⟩
      apply compareConjugate hc
      simpa only [chooseMax, dif_pos hf] using hf.choose_spec.2
  · exact ⟨∅, by simp, fun P hP => (h ⟨P, hP⟩).elim⟩

end OMA.P_mo_376465

open OMA.S_mo_376465 OMA.P_mo_376465

theorem OMA.solution : type_of% @OMA.S_mo_376465.main := by
  intro K _ _ A _ _ _ _ _ _ _ hJZ
  exact typeFiniteness hJZ
