import OMAStatements.S_mo_442760
import Mathlib

namespace Aux442760
open Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable abbrev κ := IsLocalRing.ResidueField (PadicComplexInt p)

noncomputable abbrev res : PadicComplexInt p →+* κ p := IsLocalRing.residue (PadicComplexInt p)

lemma v_eq (x : PadicComplex p) : ((Valued.v x : NNReal) : ℝ) = ‖x‖ := by
  rw [PadicComplex.norm_eq_norm]
  simp only [Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding]
  rw [Valuation.embedding_restrict]

lemma mem_iff (x : PadicComplex p) : x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by
  rw [← v_eq]
  show Valued.v x ≤ 1 ↔ _
  exact (NNReal.coe_le_one).symm

lemma res_eq_zero (x : PadicComplexInt p) (hx : ‖(x : PadicComplex p)‖ < 1) : res p x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u : PadicComplexInt p) : PadicComplex p) * ((u⁻¹ : (PadicComplexInt p)ˣ) : PadicComplexInt p) = 1 := by
    have := u.mul_inv
    exact_mod_cast congrArg (Subtype.val) this
  have h2 := congrArg norm h1
  rw [norm_mul, norm_one] at h2
  have h3 : ‖(((u⁻¹ : (PadicComplexInt p)ˣ) : PadicComplexInt p) : PadicComplex p)‖ ≤ 1 :=
    (mem_iff p _).1 (Subtype.property _)
  nlinarith [norm_nonneg ((u : PadicComplexInt p) : PadicComplex p)]

lemma res_eq_of_close (x y : PadicComplexInt p)
    (h : ‖(x : PadicComplex p) - (y : PadicComplex p)‖ < 1) : res p x = res p y := by
  have := res_eq_zero p (x - y) (by simpa using h)
  rw [map_sub, sub_eq_zero] at this
  exact this

lemma mem_of_integral (α : PadicComplex p) (h : IsIntegral (PadicComplexInt p) α) :
    α ∈ PadicComplexInt p := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]; exact y.2

instance algClosed : IsAlgClosed (κ p) := by
  apply IsAlgClosed.of_exists_root
  intro q hq hirr
  obtain ⟨Q0, hQ0⟩ := Polynomial.map_surjective (res p) IsLocalRing.residue_surjective q
  obtain ⟨Q, hQmap, hQdeg, hQmonic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts _).2 ⟨Q0, hQ0⟩) hq
  have hdeg : (Q.map (algebraMap (PadicComplexInt p) (PadicComplex p))).degree ≠ 0 := by
    rw [hQmonic.degree_map, hQdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral (PadicComplexInt p) α :=
    ⟨Q, hQmonic, by rw [Polynomial.eval₂_eq_eval_map]; exact hα⟩
  have hmem := mem_of_integral p α hint
  have hroot : Q.eval (⟨α, hmem⟩ : PadicComplexInt p) = 0 := by
    apply Subtype.ext
    have := Polynomial.eval_map_apply (p := Q) (algebraMap (PadicComplexInt p) (PadicComplex p))
      (⟨α, hmem⟩ : PadicComplexInt p)
    exact this.symm.trans hα
  refine ⟨res p ⟨α, hmem⟩, ?_⟩
  rw [← hQmap, Polynomial.eval_map_apply, hroot, map_zero]

lemma natCast_res_zero : ((p : ℕ) : κ p) = 0 := by
  have h : ‖(((p : ℕ) : PadicComplexInt p) : PadicComplex p)‖ < 1 := by
    rw [← v_eq]
    push_cast
    rw [PadicComplex.valuation_p]
    have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    push_cast
    rw [one_div]
    exact inv_lt_one_of_one_lt₀ this
  have := res_eq_zero p _ h
  rwa [map_natCast] at this

instance charPκ : CharP (κ p) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (natCast_res_zero p)

noncomputable instance algκ : Algebra (ZMod p) (κ p) := ZMod.algebra _ p

/-- the embedding of the p-adic integers -/
noncomputable def ιZ : ℤ_[p] →+* PadicComplexInt p :=
  RingHom.codRestrict (((algebraMap (PadicAlgCl p) (PadicComplex p)).comp
    (algebraMap ℚ_[p] (PadicAlgCl p))).comp (PadicInt.Coe.ringHom)) (PadicComplexInt p) (by
    intro c
    rw [mem_iff]
    show ‖(((c : ℚ_[p]) : PadicAlgCl p) : PadicComplex p)‖ ≤ 1
    rw [PadicComplex.norm_extends, PadicAlgCl.norm_extends]
    exact c.norm_le_one)

lemma ιZ_norm (c : ℤ_[p]) : ‖((ιZ p c : PadicComplexInt p) : PadicComplex p)‖ = ‖c‖ := by
  show ‖(((c : ℚ_[p]) : PadicAlgCl p) : PadicComplex p)‖ = _
  rw [PadicComplex.norm_extends, PadicAlgCl.norm_extends]
  rfl

lemma ψ_eq : (res p).comp (ιZ p) = (algebraMap (ZMod p) (κ p)).comp PadicInt.toZMod := by
  ext c
  have h1 := PadicInt.toZMod_spec c
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at h1
  have h2 : res p (ιZ p c) = res p (ιZ p (ZMod.cast (PadicInt.toZMod c))) := by
    apply res_eq_of_close
    have : ((ιZ p c : PadicComplexInt p) : PadicComplex p) -
        ((ιZ p (ZMod.cast (PadicInt.toZMod c)) : PadicComplexInt p) : PadicComplex p) =
        ((ιZ p (c - ZMod.cast (PadicInt.toZMod c)) : PadicComplexInt p) : PadicComplex p) := by
      rw [map_sub]; rfl
    rw [this, ιZ_norm]
    exact h1
  show res p (ιZ p c) = algebraMap (ZMod p) (κ p) (PadicInt.toZMod c)
  rw [h2, ← ZMod.natCast_val, map_natCast, map_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZMod c), map_natCast]

lemma coeff_norm_le (b : PadicAlgCl p) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖(minpoly ℚ_[p] b).coeff n‖ ≤ 1 := by
  set m := minpoly ℚ_[p] b with hm
  have hmonic : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral b)
  rcases lt_trichotomy n m.natDegree with hn | hn | hn
  · have h1 : spectralValueTerms m n ≤ spectralValue m :=
      le_ciSup (spectralValueTerms_bddAbove m) n
    have h2 : spectralValue m = ‖b‖ := rfl
    rw [h2] at h1
    simp only [spectralValueTerms, if_pos hn] at h1
    by_contra hlt
    rw [not_le] at hlt
    have hpos : (0 : ℝ) < 1 / ((m.natDegree : ℝ) - n) := by
      apply one_div_pos.2
      have : (n : ℝ) < m.natDegree := by exact_mod_cast hn
      linarith
    have := Real.one_lt_rpow hlt hpos
    linarith
  · rw [hn, hmonic.coeff_natDegree, norm_one]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, norm_zero]; exact zero_le_one

lemma algebraic_of_algCl (b : PadicAlgCl p) (hb : ‖b‖ ≤ 1)
    (hmem : (b : PadicComplex p) ∈ PadicComplexInt p) :
    IsIntegral (ZMod p) (res p ⟨(b : PadicComplex p), hmem⟩) := by
  set m := minpoly ℚ_[p] b with hm
  have hmonic : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral b)
  have hlift : m ∈ Polynomial.lifts (PadicInt.Coe.ringHom (p := p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨m.coeff n, coeff_norm_le p b hb n⟩, rfl⟩
  obtain ⟨M, hMmap, -, hMmonic⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmonic
  have h0 : M.eval₂ (ιZ p) (⟨(b : PadicComplex p), hmem⟩ : PadicComplexInt p) = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ M (ιZ p) (PadicComplexInt p).subtype
      (⟨(b : PadicComplex p), hmem⟩ : PadicComplexInt p)
    have h2 : ((PadicComplexInt p).subtype.comp (ιZ p)) =
        ((algebraMap (PadicAlgCl p) (PadicComplex p)).comp
          (algebraMap ℚ_[p] (PadicAlgCl p))).comp (PadicInt.Coe.ringHom) := rfl
    have h3 : M.eval₂ (((algebraMap (PadicAlgCl p) (PadicComplex p)).comp
          (algebraMap ℚ_[p] (PadicAlgCl p))).comp (PadicInt.Coe.ringHom)) (b : PadicComplex p) = 0 := by
      rw [← Polynomial.eval₂_map, hMmap, ← Polynomial.eval₂_map]
      have h4 := Polynomial.eval_map_apply (p := m.map (algebraMap ℚ_[p] (PadicAlgCl p)))
        (algebraMap (PadicAlgCl p) (PadicComplex p)) b
      have h5 : (m.map (algebraMap ℚ_[p] (PadicAlgCl p))).eval b = 0 := by
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]
        exact minpoly.aeval _ _
      rw [h5, map_zero] at h4
      rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
      rw [Polynomial.map_map] at h4
      exact h4
    rw [h2] at h1
    exact h1.trans h3
  have h6 := Polynomial.hom_eval₂ M (ιZ p) (res p) (⟨(b : PadicComplex p), hmem⟩ : PadicComplexInt p)
  rw [h0, map_zero, ψ_eq] at h6
  refine ⟨M.map PadicInt.toZMod, hMmonic.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact h6.symm

instance algebraicκ : Algebra.IsAlgebraic (ZMod p) (κ p) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨b, hb⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt
    (a : PadicComplex p) zero_lt_one
  rw [dist_eq_norm] at hb
  have ha : ‖(a : PadicComplex p)‖ ≤ 1 := (mem_iff p _).1 a.2
  have hbn : ‖(b : PadicComplex p)‖ ≤ 1 := by
    have h1 := PadicComplex.isNonarchimedean p (a : PadicComplex p) ((b : PadicComplex p) - a)
    rw [add_sub_cancel, norm_sub_rev] at h1
    exact h1.trans (max_le ha hb.le)
  have hmem : (b : PadicComplex p) ∈ PadicComplexInt p := (mem_iff p _).2 hbn
  have hres : res p a = res p ⟨(b : PadicComplex p), hmem⟩ := res_eq_of_close p _ _ hb
  show IsAlgebraic (ZMod p) (res p a)
  rw [hres]
  rw [PadicComplex.norm_extends] at hbn
  exact (algebraic_of_algCl p b hbn hmem).isAlgebraic

end Aux442760

theorem OMA.solution : type_of% @OMA.S_mo_442760.main := by
  intro p hp
  have : IsAlgClosure (ZMod p) (Aux442760.κ p) := ⟨Aux442760.algClosed p, Aux442760.algebraicκ p⟩
  exact ⟨(IsAlgClosure.equiv (ZMod p) (Aux442760.κ p) (AlgebraicClosure (ZMod p))).toRingEquiv⟩
