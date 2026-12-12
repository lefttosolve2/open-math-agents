import OMAStatements.S_mo_298796

-- Credit: @para1lel

namespace OMA.R_mo_298796_R1

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_298796

private lemma restriction_zero {A : Type} [Ring A] {X P S : ModuleCat.{0} A}
    [IsSimpleModule A S] (f : X ⟶ P)
    (hsmall : ∀ U : Submodule A P, f.hom.range ⊔ U = ⊤ → U = ⊤)
    (h : P ⟶ S) : f ≫ h = 0 := by
  by_contra hne
  have hne' : (f ≫ h).hom ≠ 0 := fun he => hne (ModuleCat.hom_injective he)
  have hsurj := LinearMap.surjective_of_ne_zero hne'
  have htop : f.hom.range ⊔ h.hom.ker = ⊤ := by
    apply top_unique
    intro p _
    obtain ⟨x, hx⟩ := hsurj (h.hom p)
    change h.hom (f.hom x) = h.hom p at hx
    have hk : p - f.hom x ∈ h.hom.ker := by
      change h.hom (p - f.hom x) = 0
      rw [map_sub, hx, sub_self]
    have he := Submodule.add_mem_sup (LinearMap.mem_range_self f.hom x) hk
    rwa [add_comm (f.hom x), sub_add_cancel] at he
  have hz := LinearMap.ker_eq_top.mp (hsmall h.hom.ker htop)
  exact hne (by simp [show h = 0 from ModuleCat.hom_injective hz])

private lemma extension_restriction_zero {A : Type} [Ring A] {X P S : ModuleCat.{0} A}
    [IsSimpleModule A S] [HasExt.{1} (ModuleCat.{0} A)] [Projective P] (f : X ⟶ P)
    (hsmall : ∀ U : Submodule A P, f.hom.range ⊔ U = ⊤ → U = ⊤) (n : ℕ)
    (e : Ext P S n) : (Ext.mk₀ f).comp e (zero_add n) = 0 := by
  cases n with
  | zero =>
    obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective P S).surjective e
    rw [Ext.mk₀_comp_mk₀, restriction_zero f hsmall h, Ext.mk₀_zero]
  | succ n => rw [e.eq_zero_of_projective, Ext.comp_zero]

private lemma shift_subsingleton {A : Type} [Ring A] {S : ModuleCat.{0} A}
    [IsSimpleModule A S] [HasExt.{1} (ModuleCat.{0} A)]
    {C : ShortComplex (ModuleCat.{0} A)} (hC : C.ShortExact) [Projective C.X₂]
    (hsmall : ∀ U : Submodule A C.X₂, C.f.hom.range ⊔ U = ⊤ → U = ⊤) (n : ℕ) :
    Subsingleton (Ext C.X₃ S (n + 1)) ↔ Subsingleton (Ext C.X₁ S n) := by
  have hdeg : 1 + n = n + 1 := Nat.add_comm 1 n
  constructor
  · intro he
    let := he
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hC S e hdeg (Subsingleton.elim _ _)
    exact hb.symm.trans (extension_restriction_zero C.f hsmall n b)
  · intro he
    let := he
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₃ hC S e
      ((Ext.mk₀ C.g).comp e (zero_add (n + 1))).eq_zero_of_projective hdeg
    exact hb.symm.trans (by rw [Subsingleton.elim b 0, Ext.comp_zero])

private lemma hom_subsingleton {A : Type} [Ring A] {S : ModuleCat.{0} A}
    [IsSimpleModule A S] [HasExt.{1} (ModuleCat.{0} A)]
    {C : ShortComplex (ModuleCat.{0} A)} (hC : C.ShortExact) [Projective C.X₂]
    (hsmall : ∀ U : Submodule A C.X₂, C.f.hom.range ⊔ U = ⊤ → U = ⊤) :
    Subsingleton (Ext C.X₃ S 0) ↔ Subsingleton (C.X₂ ⟶ S) := by
  constructor
  · intro he
    let := he
    apply subsingleton_of_forall_eq 0
    intro h
    obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₂ hC S (Ext.mk₀ h)
      (extension_restriction_zero C.f hsmall 0 (Ext.mk₀ h))
    apply (Ext.mk₀_bijective C.X₂ S).injective
    rw [← he, Subsingleton.elim e 0, Ext.comp_zero, Ext.mk₀_zero]
  · intro hh
    let := hh
    let : Epi C.g := hC.epi_g
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective C.X₃ S).surjective e
    have hz : h = 0 := (cancel_epi C.g).mp (Subsingleton.elim _ _)
    rw [hz, Ext.mk₀_zero]

private lemma tower_subsingleton {A : Type} [Ring A] {S : ModuleCat.{0} A}
    [IsSimpleModule A S] [HasExt.{1} (ModuleCat.{0} A)] (X P : ℕ → ModuleCat.{0} A)
    (f : ∀ i, X (i + 1) ⟶ P i) (g : ∀ i, P i ⟶ X i)
    (h : ∀ i, Projective (P i) ∧ Function.Injective (f i).hom ∧
      Function.Surjective (g i).hom ∧ (g i).hom.ker = (f i).hom.range ∧
      ∀ U : Submodule A (P i), (f i).hom.range ⊔ U = ⊤ → U = ⊤)
    (j n : ℕ) : Subsingleton (Ext (X j) S n) ↔ Subsingleton (P (j + n) ⟶ S) := by
  let C (i : ℕ) := ShortComplex.moduleCatMkOfKerLERange (f i) (g i) (h i).2.2.2.1.ge
  have hC (i : ℕ) : (C i).ShortExact := by
    refine
      { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker (C i)).mpr ?_
        mono_f := (ModuleCat.mono_iff_injective (C i).f).mpr ?_
        epi_g := (ModuleCat.epi_iff_surjective (C i).g).mpr ?_ }
    · exact (h i).2.2.2.1.symm
    · exact (h i).2.1
    · exact (h i).2.2.1
  induction n generalizing j with
  | zero =>
    let : Projective (C j).X₂ := (h j).1
    rw [Nat.add_zero]
    exact hom_subsingleton (S := S) (hC j) (h j).2.2.2.2
  | succ n ih =>
    let : Projective (C j).X₂ := (h j).1
    rw [show j + (n + 1) = j + 1 + n by omega]
    exact (shift_subsingleton (S := S) (hC j) (h j).2.2.2.2 n).trans (ih (j + 1))

/-- Some simple in a connected nonsemisimple symmetric algebra is absent from the
quotients of all sufficiently late terms of a resolution by projective covers. -/
def H1 : Prop :=
  ∃ (K A : Type) (_ : Field K) (_ : Ring A) (_ : Algebra K A),
    FiniteDimensional K A ∧ IsSymmetricAlgebra K A ∧ IsConnectedAlgebra A ∧
    ¬ IsSemisimpleRing A ∧
    ∃ (S : Type) (_ : AddCommGroup S) (_ : Module A S), IsSimpleModule A S ∧
      ∀ (X P : ℕ → ModuleCat.{0} A) (f : ∀ i, X (i + 1) ⟶ P i) (g : ∀ i, P i ⟶ X i),
        X 0 = ModuleCat.of A S →
        (∀ i, Projective (P i) ∧ Function.Injective (f i).hom ∧
          Function.Surjective (g i).hom ∧ (g i).hom.ker = (f i).hom.range ∧
          ∀ U : Submodule A (P i), (f i).hom.range ⊔ U = ⊤ → U = ⊤) →
        ∃ m : ℕ, ∀ n, m ≤ n → Subsingleton (P n ⟶ ModuleCat.of A S)

/-- Modules over finite-dimensional algebras admit projective covers. -/
def H2 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A], FiniteDimensional K A →
    ∀ Y : ModuleCat.{0} A,
      ∃ (X P : ModuleCat.{0} A) (f : X ⟶ P) (g : P ⟶ Y),
        Projective P ∧ Function.Injective f.hom ∧ Function.Surjective g.hom ∧
        g.hom.ker = f.hom.range ∧ ∀ U : Submodule A P, f.hom.range ⊔ U = ⊤ → U = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_mo_298796.main := by
  classical
  rintro ⟨K, A, _, _, _, hfin, hsym, hconn, hns, S, _, _, hS, htail⟩ hcover
  refine ⟨K, A, inferInstance, inferInstance, inferInstance, hfin, hsym, hconn, hns,
    S, inferInstance, inferInstance, hS, ?_⟩
  let : IsSimpleModule A (ModuleCat.of A S) := hS
  letI := HasExt.standard (ModuleCat.{0} A)
  choose next term incl proj h using hcover K A hfin
  let X : ℕ → ModuleCat.{0} A := Nat.rec (ModuleCat.of A S) (fun _ Y => next Y)
  obtain ⟨m, hm⟩ := htail X (fun i => term (X i)) (fun i => incl (X i)) (fun i => proj (X i))
    rfl (fun i => h (X i))
  refine ⟨m, fun n hn => ?_⟩
  exact (tower_subsingleton (S := ModuleCat.of A S) X (fun i => term (X i))
    (fun i => incl (X i)) (fun i => proj (X i)) (fun i => h (X i)) 0 n).mpr
      (by simpa only [Nat.zero_add] using hm n hn)

end OMA.R_mo_298796_R1
