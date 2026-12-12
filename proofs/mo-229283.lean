import OMAStatements.S_mo_229283

/-!
# A prescribed basis, arbitrary lifts, and the obstruction over GL

Source: https://mathoverflow.net/questions/229283
Credit: @czm111111

Apply the determinant trick twice. Relations are divisible by x inside the
relation module itself, and hence are killed by some s congruent to 1 mod x.
That module is torsion-free. The cokernel is also killed by such an s, so it
can embed in a free module precisely when it vanishes. For existence of good
lifts, change coordinates by an invertible lift of the transition matrix.
A ring section supplies one by lifting a matrix and its right inverse.
-/

noncomputable section

namespace OMA.BasisLift

open Module OMA.S_mo_229283
open scoped Pointwise

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  {x : R} {m : ℕ} {v : Basis (Fin m) (residue x) (P ⧸ multiple x P)}
  {u : Fin m → P}

abbrev red (x : R) := Ideal.Quotient.mk (Ideal.span {x})

lemma reduceSum (x : R) (a : Fin m → R) (z : Fin m → P) :
    (multiple x P).mkQ (∑ i, a i • z i) =
      ∑ i, red x (a i) • (multiple x P).mkQ (z i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul (residue x) _ _).symm

lemma nonzero {s : R} (hx : Prime x) (hs : s - 1 ∈ Ideal.span {x}) : s ≠ 0 := by
  rintro rfl
  have h : (1 : R) ∈ Ideal.span {x} := by
    simpa using (Ideal.span {x}).neg_mem hs
  exact hx.not_isUnit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h))

lemma relDiv (hu : Lifts v u) (a : Fin m → R) (ha : ∑ i, a i • u i = 0) :
    ∀ i, x ∣ a i := by
  have hq : ∑ i, red x (a i) • v i = 0 := by
    simp_rw [← hu _]
    rw [← reduceSum, ha, map_zero]
  intro i
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (Fintype.linearIndependent_iff.mp v.linearIndependent _ hq i))

lemma independent [IsDomain R] [IsNoetherianRing R] [Module.Projective R P]
    (hx : Prime x) (hu : Lifts v u) : LinearIndependent R u := by
  let f := Fintype.linearCombination R u
  let K := LinearMap.ker f
  have hK : K ≤ Ideal.span {x} • K := by
    rw [Submodule.ideal_span_singleton_smul]
    intro a ha
    have ha' : f a = 0 := LinearMap.mem_ker.mp ha
    choose b hb using relDiv hu a ha'
    have h : x • b = a := funext fun i => (hb i).symm
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨b, ?_, h⟩
    rw [← h, map_smul] at ha'
    exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp ha').resolve_left hx.ne_zero)
  obtain ⟨s, hs, hkill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ K
      (isNoetherian_def.mp inferInstance K) hK
  refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
  have h := hkill a (LinearMap.mem_ker.mpr ha)
  have ha0 := (smul_eq_zero.mp h).resolve_left (nonzero hx hs)
  simp [ha0]

lemma killed [Module.Finite R P] (hx : Prime x) (hu : Lifts v u) :
    ∃ s : R, s ≠ 0 ∧ x ∣ s - 1 ∧ ∀ p : P, s • p ∈ Submodule.span R (Set.range u) := by
  let C := Submodule.span R (Set.range u)
  have h : (⊤ : Submodule R P) ≤ C ⊔ Ideal.span {x} • (⊤ : Submodule R P) := by
    intro p _
    let q := (multiple x P).mkQ
    choose a ha using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {x})
      (v.equivFun (q p) i)
    let w := ∑ i, a i • u i
    have hw : w ∈ C := (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨a, rfl⟩
    have he : q w = q p := by
      dsimp only [q, w]
      rw [reduceSum]
      simp_rw [hu _, red, ha]
      exact v.sum_equivFun _
    refine Submodule.mem_sup.mpr ⟨w, hw, p - w, ?_, by abel⟩
    apply (Submodule.Quotient.mk_eq_zero (multiple x P)).mp
    change q (p - w) = 0
    rw [map_sub, he, sub_self]
  obtain ⟨s, hs, hs'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := R) (M := P)) le_rfl h
  exact ⟨s, nonzero hx hs, Ideal.mem_span_singleton.mp hs, fun p =>
    hs' ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨p, Submodule.mem_top, rfl⟩)⟩

lemma fullOfEmbedding [IsDomain R] {C : Submodule R P} {s : R} (hs : s ≠ 0)
    (h : ∀ p : P, s • p ∈ C) {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] (f : (P ⧸ C) →ₗ[R] F) (hf : Function.Injective f) : C = ⊤ := by
  apply top_unique
  intro p _
  have hp : C.mkQ (s • p) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (h p)
  have hz : s • f (C.mkQ p) = 0 := by rw [← map_smul, ← map_smul, hp, map_zero]
  apply (Submodule.Quotient.mk_eq_zero C).mp
  apply hf
  rw [map_zero]
  exact (smul_eq_zero.mp hz).resolve_left hs

/-! Matrix computations. A column gives coefficients with respect to the
family on the right of the linear combination. -/

def cols (b : Basis (Fin m) R P) (z : Fin m → P) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => b.equivFun (z j) i

lemma product (b : Basis (Fin m) R P) (z : Fin m → P) (A : Matrix (Fin m) (Fin m) R)
    (h : ∀ j, ∑ i, A i j • z i = b j) : cols b z * A = 1 := by
  ext i j
  have e := congrArg (fun p => b.equivFun p i) (h j)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Basis.equivFun_self] at e
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [eq_comm (a := j)] at e
  exact (Finset.sum_congr rfl fun k _ => mul_comm (cols b z i k) (A k j)).trans e

lemma undo (A B : Matrix (Fin m) (Fin m) R) (h : A * B = 1) (z : Fin m → P) (j : Fin m) :
    ∑ i, B i j • ∑ k, A k i • z k = z j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, (A * B) k j • z k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    _ = _ := by simp [h, Matrix.one_apply, ite_smul]

lemma transitionRightInv (v : Basis (Fin m) (residue x) (P ⧸ multiple x P))
    (b : Basis (Fin m) R P) :
    ∃ D : Matrix (Fin m) (Fin m) (residue x), transition v b * D = 1 := by
  choose z hz using fun j => (multiple x P).mkQ_surjective (v j)
  refine ⟨(red x).mapMatrix (cols b z), ?_⟩
  apply product v (fun i => (multiple x P).mkQ (b i))
  intro j
  change ∑ i, red x (b.equivFun (z j) i) • (multiple x P).mkQ (b i) = v j
  rw [← reduceSum, b.sum_equivFun, hz]

lemma liftMatrix (w b : Basis (Fin m) R P) (hw : Lifts v w) :
    ∃ A B : Matrix (Fin m) (Fin m) R, A * B = 1 ∧
      ∀ i j, Ideal.Quotient.mk (Ideal.span {x}) (A i j) = transition v b i j := by
  refine ⟨cols w b, cols b w, product w b _ (fun j => b.sum_equivFun _), ?_⟩
  intro i j
  have h : ∑ k, red x (w.equivFun (b j) k) • v k = (multiple x P).mkQ (b j) := by
    simp_rw [← hw _]
    rw [← reduceSum, w.sum_equivFun]
  change red x (w.equivFun (b j) i) = v.equivFun ((multiple x P).mkQ (b j)) i
  rw [← h]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Basis.equivFun_self]
  simp [mul_ite]

lemma promote (v : Basis (Fin m) (residue x) (P ⧸ multiple x P))
    (b : Basis (Fin m) R P) (A B : Matrix (Fin m) (Fin m) R) (h : A * B = 1)
    (ha : ∀ i j, Ideal.Quotient.mk (Ideal.span {x}) (A i j) = transition v b i j) :
    CanLift v := by
  let w := fun j => ∑ i, B i j • b i
  refine ⟨w, ?_, ?_⟩
  · have hr : (red x).mapMatrix A = transition v b := Matrix.ext ha
    have hm : transition v b * (red x).mapMatrix B = 1 := by
      rw [← hr, ← map_mul, h, map_one]
    have t (i : Fin m) : (multiple x P).mkQ (b i) = ∑ k, transition v b k i • v k :=
      (v.sum_equivFun _).symm
    intro j
    dsimp only [w]
    rw [reduceSum]
    simp_rw [t]
    exact undo _ _ hm v j
  · apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun R).mpr
      ⟨fun i => A i j, undo B A (mul_eq_one_comm.mp h) b j⟩

end OMA.BasisLift

open Module OMA.S_mo_229283 OMA.BasisLift

theorem OMA.solution : type_of% @OMA.S_mo_229283.main := by
  intro R P _ _ _ _ _ _ _ x hx m v
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨u, hu, hs⟩
    let w := Basis.mk (independent hx hu) hs.ge
    have hw : Lifts v w := by simpa only [w, Basis.coe_mk] using hu
    exact ⟨⟨w⟩, fun b => liftMatrix w b hw⟩
  · rintro ⟨⟨b⟩, h⟩
    obtain ⟨A, B, e, ha⟩ := h b
    exact promote v b A B e ha
  · rintro ⟨σ, hσ⟩ ⟨b⟩
    obtain ⟨D, hd⟩ := transitionRightInv v b
    apply promote v b (σ.mapMatrix (transition v b)) (σ.mapMatrix D)
    · rw [← map_mul, hd, map_one]
    · exact fun i j => hσ (transition v b i j)
  · intro u hu C
    obtain ⟨s, hs, hd, hk⟩ := killed hx hu
    refine ⟨independent hx hu, ⟨s, hs, hd, hk⟩, ⟨?_, ?_⟩⟩
    · intro h
      refine ⟨PUnit, inferInstance, inferInstance, inferInstance, 0, ?_⟩
      have : Subsingleton (P ⧸ C) := by rw [h]; infer_instance
      exact fun _ _ _ => Subsingleton.elim _ _
    · rintro ⟨F, a, b, c, f, hf⟩
      exact fullOfEmbedding hs hk f hf

end
