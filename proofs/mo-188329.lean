import OMAStatements.S_mo_188329

open OMA.S_mo_188329

namespace MO188329

noncomputable def ev0 (k : Type) [Field k] : Polynomial (Polynomial k) →ₐ[k] Polynomial k :=
  Polynomial.eval₂AlgHom (AlgHom.id k (Polynomial k)) 0 (fun _ => Commute.zero_right _)

noncomputable def gg (k : Type) [Field k] : Polynomial (Polynomial k) →ₐ[k] Polynomial k :=
  (Algebra.ofId k (Polynomial k)).comp ((Polynomial.aeval (0 : k)).comp (ev0 k))

lemma ev0_apply (k : Type) [Field k] (p : Polynomial (Polynomial k)) : ev0 k p = p.coeff 0 := by
  simp [ev0, Polynomial.eval₂AlgHom_apply, Polynomial.coeff_zero_eq_eval_zero]

lemma gg_apply (k : Type) [Field k] (p : Polynomial (Polynomial k)) :
    gg k p = Polynomial.C ((p.coeff 0).coeff 0) := by
  simp [gg, ev0_apply, Polynomial.coeff_zero_eq_aeval_zero, Algebra.ofId_apply]

lemma mem_iff (k : Type) [Field k] (p : Polynomial (Polynomial k)) :
    p ∈ AlgHom.equalizer (ev0 k) (gg k) ↔ p.coeff 0 = Polynomial.C ((p.coeff 0).coeff 0) := by
  rw [AlgHom.mem_equalizer, ev0_apply, gg_apply]


lemma coeff_mul_one {R : Type} [CommRing R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp

lemma not_noeth (k : Type) [Field k] :
    ¬ IsNoetherianRing (AlgHom.equalizer (ev0 k) (gg k)) := by
  intro hN
  set S := AlgHom.equalizer (ev0 k) (gg k) with hS
  let J : Ideal S := RingHom.ker ((ev0 k).toRingHom.comp S.val.toRingHom)
  have hJ : ∀ x : S, x ∈ J ↔ x.1.coeff 0 = 0 := by
    intro x
    rw [RingHom.mem_ker]
    simp [ev0_apply]
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian J
  let D : ℕ := T.sup (fun t => (t.1.coeff 1).natDegree)
  let K : Ideal S :=
    { carrier := {x | x.1.coeff 0 = 0 ∧ (x.1.coeff 1).natDegree ≤ D}
      add_mem' := by
        rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
        refine ⟨by simp [ha0, hb0], ?_⟩
        have : ((a + b : S).1.coeff 1) = a.1.coeff 1 + b.1.coeff 1 := by simp
        rw [this]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le ha1 hb1)
      zero_mem' := by simp
      smul_mem' := by
        rintro c x ⟨hx0, hx1⟩
        have hc := (mem_iff k c.1).1 c.2
        have h0 : (c • x).1.coeff 0 = 0 := by
          simp [Polynomial.mul_coeff_zero, hx0]
        refine ⟨h0, ?_⟩
        have : (c • x).1.coeff 1 = c.1.coeff 0 * x.1.coeff 1 := by
          show (c.1 * x.1).coeff 1 = _
          rw [coeff_mul_one, hx0]
          ring
        rw [this, hc]
        exact (Polynomial.natDegree_C_mul_le _ _).trans hx1 }
  have hTK : (Ideal.span (T : Set S)) ≤ K := by
    rw [Ideal.span_le]
    intro t ht
    have htJ : t ∈ J := by
      rw [← hT]
      exact Submodule.subset_span ht
    refine ⟨(hJ t).1 htJ, ?_⟩
    exact Finset.le_sup (f := fun t : S => (t.1.coeff 1).natDegree) ht
  let a : Polynomial k := Polynomial.X ^ (D + 1)
  let z : Polynomial (Polynomial k) := Polynomial.X * Polynomial.C a
  have hz : z ∈ S := by
    rw [hS, mem_iff]
    simp [z]
  let Z : S := ⟨z, hz⟩
  have hZJ : Z ∈ J := by
    rw [hJ]
    simp [Z, z]
  have hZK : Z ∈ K := hTK (by rw [show Ideal.span (T : Set S) = J from hT]; exact hZJ)
  have h := hZK.2
  have hc1 : Z.1.coeff 1 = a := by
    simp [Z, z]
  rw [hc1] at h
  simp [a] at h

end MO188329

theorem OMA.solution : type_of% @OMA.S_mo_188329.main := by
  intro k _
  refine ⟨MO188329.ev0 k, MO188329.gg k, MO188329.not_noeth k, ?_⟩
  intro hfg
  apply MO188329.not_noeth k
  have : Algebra.FiniteType k (AlgHom.equalizer (MO188329.ev0 k) (MO188329.gg k)) :=
    (Subalgebra.fg_iff_finiteType (AlgHom.equalizer (MO188329.ev0 k) (MO188329.gg k))).1 hfg
  exact Algebra.FiniteType.isNoetherianRing k (AlgHom.equalizer (MO188329.ev0 k) (MO188329.gg k))
