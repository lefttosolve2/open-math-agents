import OMAStatements.S_mo_326100
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace Mo326100

open scoped TensorProduct Polynomial

private noncomputable def p : ℚ[X] := Polynomial.X ^ 2 + 1

private lemma p_deg : p.natDegree = 2 := by
  dsimp [p]
  compute_degree!

private lemma p_ne_zero : p ≠ 0 := by
  intro h
  have := p_deg
  rw [h, Polynomial.natDegree_zero] at this
  omega

private lemma p_irred : Irreducible p := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [p_deg] at hdeg
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => p_ne_zero (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => p_ne_zero (by simp [hab, h])
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, p_deg]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C (a.coeff 0)⁻¹, ?_⟩
      have hc0 : a.coeff 0 ≠ 0 := by
        intro hc
        apply ha0
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]
      rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C (b.coeff 0)⁻¹, ?_⟩
        have hc0 : b.coeff 0 ≠ 0 := by
          intro hc
          apply hb0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc, map_zero]
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        let c := a.coeff 1
        let d := a.coeff 0
        have hc0 : c ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr ha0
          simpa [Polynomial.leadingCoeff, ha1, c] using this
        have ha_eq : a = Polynomial.C c * Polynomial.X + Polynomial.C d := by
          ext n
          match n with
          | 0 => simp [d]
          | 1 => simp [c]
          | n + 2 =>
            have hgt : a.natDegree < n + 2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have heval : p.eval (-d / c) = 0 := by
          rw [hab, Polynomial.eval_mul, ha_eq]
          have : (Polynomial.C c * Polynomial.X + Polynomial.C d).eval (-d / c) = 0 := by
            simp [mul_div_cancel₀ _ hc0]
          rw [this, zero_mul]
        have hpos : (0 : ℚ) < p.eval (-d / c) := by
          simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one]
          nlinarith [sq_nonneg (-d / c)]
        linarith

private abbrev B := AdjoinRoot p

private lemma root_sq : (AdjoinRoot.root p) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root p
  change Polynomial.eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p) (Polynomial.X ^ 2 + 1) = 0 at h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at h
  linear_combination h

private lemma counterexample : ¬ (type_of% @OMA.S_mo_326100.main) := by
  intro hmain
  have _ : Fact (Irreducible p) := ⟨p_irred⟩
  let pb : PowerBasis ℚ B := AdjoinRoot.powerBasis p_ne_zero
  have hdim : pb.dim = 2 := by
    change p.natDegree = 2
    exact p_deg
  have _ : Module.Finite ℚ B := Module.Finite.of_basis pb.basis
  have _ : Module.Flat ℚ B := inferInstance
  -- Fiber check: for every field K over ℚ, B ⊗[ℚ] K is nontrivial and reduced
  have hfib : ∀ (K : Type) [Field K] [Algebra ℚ K],
      Nontrivial (B ⊗[ℚ] K) ∧ IsReduced (B ⊗[ℚ] K) := by
    intro K _ _
    let eFin : Fin pb.dim ≃ Fin 2 := finCongr hdim
    let bas : Module.Basis (Fin 2) ℚ B := pb.basis.reindex eFin
    have hbas0 : bas 0 = 1 := by
      dsimp only [bas]
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
      simp [eFin]
    have hbas1 : bas 1 = AdjoinRoot.root p := by
      dsimp only [bas]
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
      have h1 : (eFin.symm 1 : ℕ) = 1 := by simp [eFin]
      rw [h1, pow_one]
      exact AdjoinRoot.powerBasis_gen p_ne_zero
    let c0 : B →ₗ[ℚ] ℚ := bas.coord 0
    let c1 : B →ₗ[ℚ] ℚ := bas.coord 1
    have hrepr : ∀ x : B, x = c0 x • (1 : B) + c1 x • AdjoinRoot.root p := by
      intro x
      have hs := (bas.sum_repr x).symm
      rw [Fin.sum_univ_two, hbas0, hbas1] at hs
      exact hs
    let bil : B →ₗ[ℚ] K →ₗ[ℚ] K × K :=
      { toFun := fun x =>
          { toFun := fun k => (algebraMap ℚ K (c0 x) * k, algebraMap ℚ K (c1 x) * k)
            map_add' := fun k1 k2 => by ext <;> simp [mul_add]
            map_smul' := fun q k => by
              ext <;> simp [Algebra.smul_def, mul_left_comm] }
        map_add' := fun x y => by
          ext k <;> simp [map_add, add_mul]
        map_smul' := fun q x => by
          ext k
          · change algebraMap ℚ K (c0 (q • x)) * k = q • (algebraMap ℚ K (c0 x) * k)
            rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc]
          · change algebraMap ℚ K (c1 (q • x)) * k = q • (algebraMap ℚ K (c1 x) * k)
            rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc] }
    let ψ : (B ⊗[ℚ] K) →ₗ[ℚ] K × K := TensorProduct.lift bil
    let φ : K × K → (B ⊗[ℚ] K) := fun uv => (1 : B) ⊗ₜ[ℚ] uv.1 + AdjoinRoot.root p ⊗ₜ[ℚ] uv.2
    have hψ_φ : ∀ uv : K × K, ψ (φ uv) = uv := by
      intro uv
      dsimp only [φ, ψ]
      rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      have hc01 : c0 1 = 1 := by
        rw [← hbas0]; simp [c0, Module.Basis.coord_apply, Module.Basis.repr_self]
      have hc11 : c1 1 = 0 := by
        rw [← hbas0]; simp [c1, Module.Basis.coord_apply, Module.Basis.repr_self]
      have hc0r : c0 (AdjoinRoot.root p) = 0 := by
        rw [← hbas1]; simp [c0, Module.Basis.coord_apply, Module.Basis.repr_self]
      have hc1r : c1 (AdjoinRoot.root p) = 1 := by
        rw [← hbas1]; simp [c1, Module.Basis.coord_apply, Module.Basis.repr_self]
      ext <;> simp [bil, hc01, hc11, hc0r, hc1r]
    have hφ_ψ : ∀ z : B ⊗[ℚ] K, φ (ψ z) = z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp [φ]
      | add x y hx hy =>
        dsimp [φ] at hx hy ⊢
        rw [map_add]
        simp only [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add]
        calc ((1 : B) ⊗ₜ[ℚ] (ψ x).1 + (1 : B) ⊗ₜ[ℚ] (ψ y).1) +
              (AdjoinRoot.root p ⊗ₜ[ℚ] (ψ x).2 + AdjoinRoot.root p ⊗ₜ[ℚ] (ψ y).2)
            = ((1 : B) ⊗ₜ[ℚ] (ψ x).1 + AdjoinRoot.root p ⊗ₜ[ℚ] (ψ x).2) +
              ((1 : B) ⊗ₜ[ℚ] (ψ y).1 + AdjoinRoot.root p ⊗ₜ[ℚ] (ψ y).2) := by abel
          _ = x + y := by rw [hx, hy]
      | tmul x k =>
        dsimp only [φ, ψ]
        rw [TensorProduct.lift.tmul]
        change (1 : B) ⊗ₜ[ℚ] (algebraMap ℚ K (c0 x) * k) +
          AdjoinRoot.root p ⊗ₜ[ℚ] (algebraMap ℚ K (c1 x) * k) = x ⊗ₜ[ℚ] k
        rw [← Algebra.smul_def, ← Algebra.smul_def,
          ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
          ← TensorProduct.add_tmul, ← hrepr x]
    have hnt : Nontrivial (B ⊗[ℚ] K) := by
      refine ⟨⟨(1 : B) ⊗ₜ[ℚ] (1 : K), 0, fun h => ?_⟩⟩
      have h1 := congrArg (fun z => (ψ z).1) h
      have hψ1 : ψ ((1 : B) ⊗ₜ[ℚ] (1 : K)) = (1, 0) := by
        simpa [φ] using hψ_φ (1, 0)
      rw [hψ1, map_zero] at h1
      exact one_ne_zero h1
    have hred : IsReduced (B ⊗[ℚ] K) := by
      rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
      intro z hz
      set u := (ψ z).1
      set v := (ψ z).2
      have hz_eq : z = (1 : B) ⊗ₜ[ℚ] u + AdjoinRoot.root p ⊗ₜ[ℚ] v := (hφ_ψ z).symm
      have hsq : z ^ 2 = φ (u ^ 2 - v ^ 2, 2 * u * v) := by
        rw [hz_eq, sq]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        have hr2 : AdjoinRoot.root p * AdjoinRoot.root p = -1 := by
          simpa [sq] using root_sq
        rw [hr2, TensorProduct.neg_tmul]
        dsimp [φ]
        rw [TensorProduct.tmul_sub, ← sub_eq_add_neg]
        have h2 : AdjoinRoot.root p ⊗ₜ[ℚ] (2 * u * v) =
            AdjoinRoot.root p ⊗ₜ[ℚ] (v * u) + AdjoinRoot.root p ⊗ₜ[ℚ] (u * v) := by
          rw [← TensorProduct.tmul_add]
          congr 1
          ring
        rw [h2, sq, sq]
        abel
      rw [hsq] at hz
      have hpair : (u ^ 2 - v ^ 2, 2 * u * v) = (0, 0) := by
        have := congrArg ψ hz
        rwa [hψ_φ, map_zero] at this
      have h1 : u ^ 2 - v ^ 2 = 0 := congrArg Prod.fst hpair
      have h2 : 2 * u * v = 0 := congrArg Prod.snd hpair
      have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
      have h2ne : (2 : K) ≠ 0 := by norm_num
      have huv : u * v = 0 := by
        have : (2 : K) * (u * v) = 0 := by simpa [mul_assoc] using h2
        exact (mul_eq_zero.mp this).resolve_left h2ne
      rcases mul_eq_zero.mp huv with hu | hv
      · have hv0 : v = 0 := by
          rw [hu, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at h1
          exact sq_eq_zero_iff.mp h1
        rw [hz_eq, hu, hv0]
        simp
      · have hu0 : u = 0 := by
          rw [hv, zero_pow two_ne_zero, sub_zero] at h1
          exact sq_eq_zero_iff.mp h1
        rw [hz_eq, hu0, hv]
        simp
    exact ⟨hnt, hred⟩
  -- Apply hmain to A = ℚ, B = AdjoinRoot (X^2 + 1)
  obtain ⟨I, hI_ne_top, _, hconn⟩ := hmain ℚ B hfib
  -- Since B is a field and I ≠ ⊤, I = ⊥
  have hI_bot : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI_ne_top
  -- Specialize to K = ℂ (algebraically closed over ℚ)
  have hconnC := hconn ℂ
  -- Construct explicit nontrivial idempotent e and two characters ev1, ev2 to ℂ
  let qB : B →ₐ[ℚ] (B ⧸ I) := Ideal.Quotient.mkₐ ℚ I
  let j : B ⧸ I := qB (AdjoinRoot.root p)
  have hj_sq : j * j = -1 := by
    change qB (AdjoinRoot.root p) * qB (AdjoinRoot.root p) = -(qB 1)
    rw [← map_mul, ← map_neg]
    congr 1
    simpa [sq] using root_sq
  let e : (B ⧸ I) ⊗[ℚ] ℂ :=
    (1 : B ⧸ I) ⊗ₜ[ℚ] ((1 : ℂ) / 2) - j ⊗ₜ[ℚ] (Complex.I / 2)
  have he_sq : e * e = e := by
    dsimp [e]
    rw [sub_mul, mul_sub, mul_sub]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hj_sq]
    rw [TensorProduct.neg_tmul]
    have hI2 : Complex.I / 2 * (Complex.I / 2) = -((1 : ℂ) / 4) := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I / 2 * (Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
        _ = -((1 : ℂ) / 4) := by rw [this]; ring
    rw [hI2, TensorProduct.tmul_neg, neg_neg]
    have h1 : (1 : B ⧸ I) ⊗ₜ[ℚ] ((1 : ℂ) / 2 * ((1 : ℂ) / 2)) +
        (1 : B ⧸ I) ⊗ₜ[ℚ] ((1 : ℂ) / 4) = (1 : B ⧸ I) ⊗ₜ[ℚ] ((1 : ℂ) / 2) := by
      rw [← TensorProduct.tmul_add]
      congr 1
      norm_num
    have h2 : j ⊗ₜ[ℚ] (Complex.I / 2 * ((1 : ℂ) / 2)) +
        j ⊗ₜ[ℚ] ((1 : ℂ) / 2 * (Complex.I / 2)) = j ⊗ₜ[ℚ] (Complex.I / 2) := by
      rw [← TensorProduct.tmul_add]
      congr 1
      ring
    calc ((1 : B ⧸ I) ⊗ₜ[ℚ] ((1 : ℂ) / 2 * ((1 : ℂ) / 2)) -
          j ⊗ₜ[ℚ] ((1 : ℂ) / 2 * (Complex.I / 2))) -
        (j ⊗ₜ[ℚ] (Complex.I / 2 * ((1 : ℂ) / 2)) - (1 : B ⧸ I) ⊗ₜ[ℚ] ((1 : ℂ) / 4))
        = ((1 : B ⧸ I) ⊗ₜ[ℚ] ((1 : ℂ) / 2 * ((1 : ℂ) / 2)) +
            (1 : B ⧸ I) ⊗ₜ[ℚ] ((1 : ℂ) / 4)) -
          (j ⊗ₜ[ℚ] (Complex.I / 2 * ((1 : ℂ) / 2)) +
            j ⊗ₜ[ℚ] ((1 : ℂ) / 2 * (Complex.I / 2))) := by abel
      _ = (1 : B ⧸ I) ⊗ₜ[ℚ] ((1 : ℂ) / 2) - j ⊗ₜ[ℚ] (Complex.I / 2) := by rw [h1, h2]
  -- Build two ℚ-algebra homs ev1, ev2 : (B ⧸ I) ⊗[ℚ] ℂ →ₐ[ℚ] ℂ
  let f1B : B →ₐ[ℚ] ℂ :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ ℂ) Complex.I (by
      simp [p, Complex.I_sq])
  let f2B : B →ₐ[ℚ] ℂ :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ ℂ) (-Complex.I) (by
      simp [p, Complex.I_sq])
  let f1Q : (B ⧸ I) →ₐ[ℚ] ℂ :=
    Ideal.Quotient.liftₐ I f1B (fun x hx => by
      rw [hI_bot] at hx
      simp [Ideal.mem_bot.mp hx])
  let f2Q : (B ⧸ I) →ₐ[ℚ] ℂ :=
    Ideal.Quotient.liftₐ I f2B (fun x hx => by
      rw [hI_bot] at hx
      simp [Ideal.mem_bot.mp hx])
  let ev1 : ((B ⧸ I) ⊗[ℚ] ℂ) →ₐ[ℚ] ℂ :=
    Algebra.TensorProduct.lift f1Q (AlgHom.id ℚ ℂ) (fun _ _ => Commute.all _ _)
  let ev2 : ((B ⧸ I) ⊗[ℚ] ℂ) →ₐ[ℚ] ℂ :=
    Algebra.TensorProduct.lift f2Q (AlgHom.id ℚ ℂ) (fun _ _ => Commute.all _ _)
  have hev1_e : ev1 e = 1 := by
    dsimp only [e, ev1]
    rw [map_sub, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    simp only [map_one, AlgHom.id_apply, one_mul]
    have hf1j : f1Q j = Complex.I := by
      change f1B (AdjoinRoot.root p) = Complex.I
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [hf1j]
    calc (1 : ℂ) / 2 - Complex.I * (Complex.I / 2)
        = (1 - Complex.I * Complex.I) / 2 := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  have hev2_e : ev2 e = 0 := by
    dsimp only [e, ev2]
    rw [map_sub, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    simp only [map_one, AlgHom.id_apply, one_mul]
    have hf2j : f2Q j = -Complex.I := by
      change f2B (AdjoinRoot.root p) = -Complex.I
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [hf2j]
    calc (1 : ℂ) / 2 - -Complex.I * (Complex.I / 2)
        = (1 + Complex.I * Complex.I) / 2 := by ring
      _ = 0 := by rw [Complex.I_mul_I]; norm_num
  -- Disjoint nonempty open cover of PrimeSpectrum ((B ⧸ I) ⊗[ℚ] ℂ)
  let U : Set (PrimeSpectrum ((B ⧸ I) ⊗[ℚ] ℂ)) := (PrimeSpectrum.basicOpen e : Set _)
  let V : Set (PrimeSpectrum ((B ⧸ I) ⊗[ℚ] ℂ)) := (PrimeSpectrum.basicOpen (1 - e) : Set _)
  have hU_open : IsOpen U := PrimeSpectrum.isOpen_basicOpen
  have hV_open : IsOpen V := PrimeSpectrum.isOpen_basicOpen
  have hcover : (Set.univ : Set (PrimeSpectrum ((B ⧸ I) ⊗[ℚ] ℂ))) ⊆ U ∪ V := by
    intro x _
    by_contra h
    rw [Set.mem_union, not_or] at h
    have he_mem : e ∈ x.asIdeal := by
      simpa [U, PrimeSpectrum.mem_basicOpen] using h.1
    have h1e_mem : 1 - e ∈ x.asIdeal := by
      simpa [V, PrimeSpectrum.mem_basicOpen] using h.2
    have h1_mem : (1 : (B ⧸ I) ⊗[ℚ] ℂ) ∈ x.asIdeal := by
      have := Ideal.add_mem _ he_mem h1e_mem
      simpa using this
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  have hP1 : ⟨RingHom.ker ev1.toRingHom, RingHom.ker_isPrime ev1.toRingHom⟩ ∈
      (Set.univ : Set (PrimeSpectrum ((B ⧸ I) ⊗[ℚ] ℂ))) ∩ U := by
    refine ⟨Set.mem_univ _, ?_⟩
    change e ∉ RingHom.ker ev1.toRingHom
    rw [RingHom.mem_ker]
    change ev1 e ≠ 0
    rw [hev1_e]
    exact one_ne_zero
  have hP2 : ⟨RingHom.ker ev2.toRingHom, RingHom.ker_isPrime ev2.toRingHom⟩ ∈
      (Set.univ : Set (PrimeSpectrum ((B ⧸ I) ⊗[ℚ] ℂ))) ∩ V := by
    refine ⟨Set.mem_univ _, ?_⟩
    change 1 - e ∉ RingHom.ker ev2.toRingHom
    rw [RingHom.mem_ker]
    change ev2 (1 - e) ≠ 0
    rw [map_sub, map_one, hev2_e, sub_zero]
    exact one_ne_zero
  obtain ⟨x, _, hxU, hxV⟩ :=
    hconnC.isPreconnected U V hU_open hV_open hcover ⟨_, hP1⟩ ⟨_, hP2⟩
  have h0 : e * (1 - e) = 0 := by
    calc e * (1 - e) = e - e * e := by ring
      _ = 0 := by rw [he_sq, sub_self]
  have hmul : e * (1 - e) ∉ x.asIdeal :=
    x.isPrime.mul_notMem hxU hxV
  exact hmul (h0 ▸ x.asIdeal.zero_mem)

end Mo326100

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326100.main) := Mo326100.counterexample
