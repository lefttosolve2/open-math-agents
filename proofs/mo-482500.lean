import OMAStatements.S_mo_482500
import Mathlib

namespace OMA.W250

abbrev B := MvPolynomial ℕ ℚ
abbrev C := Polynomial ℚ

noncomputable def f1 : B × C →+* ℚ := (MvPolynomial.constantCoeff).comp (RingHom.fst B C)
noncomputable def f2 : B × C →+* ℚ := (Polynomial.evalRingHom 0).comp (RingHom.snd B C)

abbrev A : Type := ↥(f1.eqLocus f2)

lemma memA (p : B × C) : p ∈ f1.eqLocus f2 ↔ MvPolynomial.constantCoeff p.1 = p.2.eval 0 := by
  simp [f1, f2, RingHom.mem_eqLocus]

noncomputable def mkA (p : B) (q : C) (h : MvPolynomial.constantCoeff p = q.eval 0) : A :=
  ⟨(p, q), (memA _).2 h⟩

lemma propA (a : A) : MvPolynomial.constantCoeff a.1.1 = a.1.2.eval 0 := (memA _).1 a.2

noncomputable def xA : A := mkA 0 Polynomial.X (by simp)

lemma extA {a b : A} (h1 : a.1.1 = b.1.1) (h2 : a.1.2 = b.1.2) : a = b :=
  Subtype.ext (Prod.ext h1 h2)

@[simp] lemma mul1 (a b : A) : (a * b).1.1 = a.1.1 * b.1.1 := rfl
@[simp] lemma mul2 (a b : A) : (a * b).1.2 = a.1.2 * b.1.2 := rfl
@[simp] lemma zero1 : (0 : A).1.1 = 0 := rfl
@[simp] lemma zero2 : (0 : A).1.2 = 0 := rfl
@[simp] lemma mkA1 (p : B) (q : C) (h) : (mkA p q h).1.1 = p := rfl
@[simp] lemma mkA2 (p : B) (q : C) (h) : (mkA p q h).1.2 = q := rfl

lemma kill (a : A) (h : xA * a = 0) : a.1.2 = 0 := by
  have := congrArg (fun z : A => z.1.2) h
  simpa [xA, Polynomial.X_ne_zero] using this

lemma kill1 (a : A) (h : xA * a = 0) : MvPolynomial.constantCoeff a.1.1 = 0 := by
  rw [propA, kill a h]; simp

lemma ann_iff (a : A) : xA * a = 0 ↔ a.1.2 = 0 := by
  constructor
  · exact kill a
  · intro h; apply extA <;> simp [xA, h]

noncomputable def e (n : ℕ) : A := mkA (MvPolynomial.X n) 0 (by simp)

@[simp] lemma e1 (n : ℕ) : (e n).1.1 = MvPolynomial.X n := rfl

lemma e_ann (n : ℕ) : xA * e n = 0 := by rw [ann_iff]; rfl

lemma Tlemma (T : A → A) (hT0 : ∀ j, xA * j = 0 → xA * T j = 0)
    (hT : ∀ a j, xA * j = 0 → T (a * j) = a * T j) :
    ∃ b : A, ∀ j, xA * j = 0 → T j = b * j := by
  have h12 : e 2 * T (e 1) = e 1 * T (e 2) := by
    rw [← hT _ _ (e_ann 1), ← hT _ _ (e_ann 2), mul_comm]
  have c12 := congrArg (fun z : A => z.1.1) h12
  simp only [mul1, e1] at c12
  have hd : (MvPolynomial.X 1 : B) ∣ MvPolynomial.X 2 * (T (e 1)).1.1 := ⟨_, c12⟩
  have hp : Prime (MvPolynomial.X 1 : B) := MvPolynomial.X_prime
  rcases hp.dvd_or_dvd hd with h | ⟨v, hv⟩
  · exact absurd (MvPolynomial.X_dvd_X.mp h) (by norm_num)
  refine ⟨mkA v (Polynomial.C (MvPolynomial.constantCoeff v)) (by simp), fun j hj => ?_⟩
  have h1j : e 1 * T j = j * T (e 1) := by
    rw [← hT _ _ hj, ← hT _ _ (e_ann 1), mul_comm]
  have c := congrArg (fun z : A => z.1.1) h1j
  simp only [mul1, e1] at c
  rw [hv] at c
  apply extA
  · simp only [mul1, mkA1]
    have hX : (MvPolynomial.X 1 : B) ≠ 0 := MvPolynomial.X_ne_zero 1
    apply mul_left_cancel₀ hX
    rw [c]; ring
  · rw [kill _ (hT0 j hj)]
    simp [kill j hj]

abbrev M := A ⧸ Ideal.span {xA}

noncomputable def phi (j : A) (hj : xA * j = 0) : Module.Dual A M :=
  Submodule.liftQ (Ideal.span {xA}) (LinearMap.mulRight A j) (by
    rw [Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simp [hj])

lemma phi_apply (j : A) (hj : xA * j = 0) (a : A) :
    phi j hj (Submodule.Quotient.mk a) = a * j := rfl

lemma dual_eq (φ : Module.Dual A M) (a : A) :
    φ (Submodule.Quotient.mk a) = a * φ (Submodule.Quotient.mk 1) := by
  rw [← smul_eq_mul, ← LinearMap.map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

lemma dual_ann (φ : Module.Dual A M) : xA * φ (Submodule.Quotient.mk 1) = 0 := by
  rw [← dual_eq]
  have : (Submodule.Quotient.mk xA : M) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Ideal.subset_span rfl)
  rw [this, map_zero]

lemma not_fin : ¬ Module.Finite A (Module.Dual A M) := by
  intro hfin
  let g : Module.Dual A M →ₗ[A] A := LinearMap.applyₗ (Submodule.Quotient.mk 1)
  have hfg : (LinearMap.range g).FG := by
    rw [← Module.Finite.iff_fg]; infer_instance
  obtain ⟨s, hs⟩ := hfg
  have hs' : ∀ z ∈ s, xA * z = 0 := by
    intro z hz
    have : z ∈ LinearMap.range g := hs ▸ Submodule.subset_span hz
    obtain ⟨φ, rfl⟩ := this
    exact dual_ann φ
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset (s.biUnion fun z => z.1.1.vars)
  let v : ℕ → ℚ := fun i => if i = N then 1 else 0
  let ψ : A →+* ℚ := ((MvPolynomial.eval v).comp (RingHom.fst B C)).comp (f1.eqLocus f2).subtype
  have hker : Submodule.span A (s : Set A) ≤ RingHom.ker ψ := by
    rw [Submodule.span_le]
    intro z hz
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    have h0 : ψ z = MvPolynomial.eval (0 : ℕ → ℚ) z.1.1 := by
      show MvPolynomial.eval v z.1.1 = _
      apply MvPolynomial.hom_congr_vars
      · ext; simp
      · intro i hi _
        have : i ≠ N := by
          rintro rfl; exact hN (Finset.mem_biUnion.2 ⟨z, hz, hi⟩)
        simp [v, this]
      · rfl
    rw [h0, MvPolynomial.eval_zero]
    exact kill1 z (hs' z hz)
  have hmem : e N ∈ LinearMap.range g := by
    refine ⟨phi (e N) (e_ann N), ?_⟩
    show phi (e N) (e_ann N) (Submodule.Quotient.mk 1) = e N
    rw [phi_apply, one_mul]
  rw [← hs] at hmem
  have := hker hmem
  rw [RingHom.mem_ker] at this
  have h1 : ψ (e N) = 1 := by
    show MvPolynomial.eval v (MvPolynomial.X N) = 1
    simp [v]
  rw [h1] at this
  exact one_ne_zero this

lemma ann_ann (a : A) (h : ∀ j, xA * j = 0 → a * j = 0) : a ∈ Ideal.span {xA} := by
  have h1 := congrArg (fun z : A => z.1.1) (h (e 0) (e_ann 0))
  simp only [mul1, e1, zero1] at h1
  have ha1 : a.1.1 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h (MvPolynomial.X_ne_zero 0)
  have hc := propA a
  rw [ha1, map_zero] at hc
  have hdvd : Polynomial.X ∣ a.1.2 := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hc.symm
  obtain ⟨q, hq⟩ := hdvd
  rw [Ideal.mem_span_singleton]
  refine ⟨mkA (MvPolynomial.C (q.eval 0)) q (by simp), ?_⟩
  apply extA
  · simp [xA, ha1]
  · simp [xA, hq]

end OMA.W250

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482500.main) := by
  intro hmain
  apply OMA.W250.not_fin
  apply hmain OMA.W250.A OMA.W250.M inferInstance
  constructor
  · rw [injective_iff_map_eq_zero]
    intro m hm
    induction m using Submodule.Quotient.induction_on with
    | H a =>
    rw [Submodule.Quotient.mk_eq_zero]
    apply OMA.W250.ann_ann
    intro j hj
    have := LinearMap.congr_fun hm (OMA.W250.phi j hj)
    exact (OMA.W250.phi_apply j hj a).symm.trans this
  · intro Ψ
    obtain ⟨b, hb⟩ := OMA.W250.Tlemma
      (fun j => if hj : OMA.W250.xA * j = 0 then Ψ (OMA.W250.phi j hj) else 0)
      (by
        intro j hj
        rw [dif_pos hj]
        have h0 : OMA.W250.phi (OMA.W250.xA * j) (by rw [hj, mul_zero]) = OMA.W250.xA • OMA.W250.phi j hj := by
          apply LinearMap.ext; intro m
          induction m using Submodule.Quotient.induction_on with
          | H a => simp only [OMA.W250.phi_apply, LinearMap.smul_apply, smul_eq_mul]; ring
        have h00 : OMA.W250.phi (OMA.W250.xA * j) (by rw [hj, mul_zero]) = 0 := by
          apply LinearMap.ext; intro m
          induction m using Submodule.Quotient.induction_on with
          | H a => simp only [OMA.W250.phi_apply, hj, mul_zero, LinearMap.zero_apply]
        rw [← smul_eq_mul, ← LinearMap.map_smul, ← h0, h00, map_zero])
      (by
        intro a j hj
        have haj : OMA.W250.xA * (a * j) = 0 := by rw [mul_left_comm, hj, mul_zero]
        rw [dif_pos hj, dif_pos haj]
        have h0 : OMA.W250.phi (a * j) haj = a • OMA.W250.phi j hj := by
          apply LinearMap.ext; intro m
          induction m using Submodule.Quotient.induction_on with
          | H c => simp only [OMA.W250.phi_apply, LinearMap.smul_apply, smul_eq_mul]; ring
        rw [h0, LinearMap.map_smul, smul_eq_mul])
    refine ⟨Submodule.Quotient.mk b, ?_⟩
    apply LinearMap.ext; intro φ
    have hj := OMA.W250.dual_ann φ
    have hφ : φ = OMA.W250.phi _ hj := by
      apply LinearMap.ext; intro m
      induction m using Submodule.Quotient.induction_on with
      | H c => rw [OMA.W250.phi_apply, OMA.W250.dual_eq]
    have := hb _ hj
    rw [dif_pos hj] at this
    rw [Module.Dual.eval_apply, OMA.W250.dual_eq, ← this, ← hφ]
