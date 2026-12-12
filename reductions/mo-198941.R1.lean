import OMAStatements.S_mo_198941

namespace OMA.R_mo_198941_R1

private noncomputable def augmentation (K G : Type) [Field K] [Group G] : MonoidAlgebra K G →+* K :=
  MonoidAlgebra.liftNCRingHom (RingHom.id K) (1 : G →* K) (fun _ _ => Commute.all _ _)

private noncomputable def augmentationSum {K G : Type} [CommRing K] [Group G] {n : ℕ}
    (a : Fin n → G) (c : Fin n → K) : MonoidAlgebra K G :=
  ∑ i, (MonoidAlgebra.single (a i) (c i) - MonoidAlgebra.single 1 (c i))

/-- An infinite simple p-group with nilpotent generic augmentation sums over
    polynomial rings in finitely many independent coefficients. -/
def H1 : Prop :=
  ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : Group G),
    IsPGroup p G ∧ IsSimpleGroup G ∧ Infinite G ∧
      ∀ (n : ℕ) (a : Fin n → G),
        IsNilpotent (augmentationSum a (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod p)))

/-- Every augmentation-zero element is a finite linear combination of differences
    between a group basis element and the identity basis element. -/
def H2 : Prop :=
  ∀ (K G : Type) [Field K] [Group G] (x : MonoidAlgebra K G), augmentation K G x = 0 →
    ∃ (n : ℕ) (a : Fin n → G) (c : Fin n → K), x = augmentationSum a c

section

private theorem specializeNilpotence {p n : ℕ} {G K : Type} [Group G] [Field K] [CharP K p]
    {a : Fin n → G}
    (h : IsNilpotent (augmentationSum a (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod p))))
    (c : Fin n → K) : IsNilpotent (augmentationSum a c) := by
  classical
  let f := MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) K) c
  simpa [augmentationSum, f, MonoidAlgebra.mapRingHom_single] using
    h.map (MonoidAlgebra.mapRingHom G f)

private theorem trivialOnSimple {K G M : Type} [Field K] [Group G] [AddCommGroup M]
    [Module (MonoidAlgebra K G) M] [IsSimpleModule (MonoidAlgebra K G) M]
    (hnil : ∀ x : MonoidAlgebra K G, augmentation K G x = 0 → IsNilpotent x)
    (g : G) (m : M) : MonoidAlgebra.of K G g • m = m := by
  by_contra hmove
  let d := MonoidAlgebra.of K G g - 1
  have hd : d • m ≠ 0 := by simpa [d, sub_smul, sub_eq_zero] using hmove
  obtain ⟨a, ha⟩ := (Submodule.span_singleton_eq_top_iff (MonoidAlgebra K G) (d • m)).mp
    (IsSimpleModule.span_singleton_eq_top (MonoidAlgebra K G) hd) m
  have hzero : augmentation K G (a * d) = 0 := by
    simp [d, augmentation, MonoidAlgebra.of_apply]
  have hu := (hnil (a * d) hzero).isUnit_one_sub
  have hkill : (1 - a * d) • m = 0 := by rw [sub_smul, one_smul, mul_smul, ha, sub_self]
  obtain ⟨u, hu⟩ := hu
  have hm : m = 0 := by
    calc
      m = (↑(u⁻¹) : MonoidAlgebra K G) • ((1 - a * d) • m) := by
        rw [← hu, ← mul_smul, Units.inv_mul, one_smul]
      _ = 0 := by rw [hkill, smul_zero]
  exact hmove (by simp [hm])

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_198941.main := by
  intro h1 h2
  obtain ⟨p, hp, G, inst, hpgroup, hsimple, hinfinite, hgeneric⟩ := h1
  refine ⟨p, hp, G, inst, hpgroup, hsimple, hinfinite, ?_⟩
  intro K _ _ M _ _ hM g m
  apply trivialOnSimple (K := K) (G := G) (M := M) _ g m
  intro x hx
  obtain ⟨n, a, c, rfl⟩ := h2 K G x hx
  exact specializeNilpotence (hgeneric n a) c

end OMA.R_mo_198941_R1
