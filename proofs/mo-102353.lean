import OMAStatements.S_mo_102353
import Mathlib

/-!
# A counting law for quadratic-order finite subgroups of SU(N)

The upper estimate counts multisets of irreducible characters. Characters
determine representations, and the polar factor of an intertwiner makes
the equivalence unitary. Nonabelian groups have at most three quarters
as many conjugacy classes as elements. This gives a uniform exponential
saving after comparison with a family of cyclic diagonal subgroups.

For the lower estimate start with an arbitrary (N−2)-subset of m-th roots
of unity. Append one fixed primitive root and correct the determinant.
Each subgroup class accounts for at most m possible spectra of generators
and each spectrum recovers at most binom(N,2) input subsets.
-/

namespace Typical
open Module Representation
noncomputable section
-- Adapted from Jiho Lee (@DPS0340), direct sums and traces in
-- proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H3.R1.H3.lean
lemma subsingleton_of_finrank_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (h : Module.finrank ℂ V = 0) : Subsingleton V :=
  (Module.finrank_zero_iff (R := ℂ) (M := V)).mp h

lemma trace_eq_zero_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Subsingleton V] (f : V →ₗ[ℂ] V) : LinearMap.trace ℂ V f = 0 := by
  have hf : f = 0 := Subsingleton.elim f 0
  rw [hf, map_zero]

lemma subrep_prod_equiv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {W₁ W₂ : Subrepresentation ρ} (hc : IsCompl W₁ W₂) :
    Nonempty ((W₁.toRepresentation.prod W₂.toRepresentation).Equiv ρ) := by
  have hc_sub : IsCompl W₁.toSubmodule W₂.toSubmodule :=
    IsCompl.mk
      (by rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, hc.disjoint.eq_bot]; rfl)
      (by rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, hc.codisjoint.eq_top]; rfl)
  let e : (W₁.toSubmodule × W₂.toSubmodule) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl _ _ hc_sub
  refine ⟨Representation.Equiv.mk e (fun g => ?_)⟩
  apply LinearMap.ext
  rintro ⟨u₁, u₂⟩
  change (W₁.toRepresentation g u₁ : V) + (W₂.toRepresentation g u₂ : V) = ρ g (u₁.1 + u₂.1)
  rw [map_add]
  rfl

lemma char_prod_eq {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) (g : G) :
    (ρ₁.prod ρ₂).character g = ρ₁.character g + ρ₂.character g := by
  unfold Representation.character
  exact LinearMap.trace_prodMap' (ρ₁ g) (ρ₂ g)

lemma subrep_isCompl_char_add {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} {W₁ W₂ : Subrepresentation ρ}
    (hc : IsCompl W₁ W₂) (g : G) :
    ρ.character g = W₁.toRepresentation.character g + W₂.toRepresentation.character g := by
  obtain ⟨φ⟩ := subrep_prod_equiv hc
  rw [← Representation.char_iso φ, char_prod_eq]

lemma subrep_isCompl_finrank_add {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} {W₁ W₂ : Subrepresentation ρ}
    (hc : IsCompl W₁ W₂) :
    Module.finrank ℂ V = Module.finrank ℂ W₁.toSubmodule + Module.finrank ℂ W₂.toSubmodule := by
  obtain ⟨φ⟩ := subrep_prod_equiv hc
  rw [← φ.toLinearEquiv.finrank_eq, Module.finrank_prod]

end
end Typical

namespace Typical
open Module Representation
noncomputable section
variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
lemma positive {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (A : Subrepresentation ρ) (h : A ≠ ⊥) :
    0 < finrank ℂ A.toSubmodule := by
  have : Nontrivial A.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
    (fun e => h (Subrepresentation.ext e))
  exact finrank_pos

/-- An irreducible constituent with an injective intertwiner. -/
lemma part (n : ℕ) : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), finrank ℂ V = n → 0 < n →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (σ : Representation ℂ G W), IsIrreducible σ ∧ 0 < finrank ℂ W ∧
      ∃ f : IntertwiningMap σ ρ, Function.Injective f := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hr hn
    have : Nontrivial V := nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ V)
    by_cases ir : IsIrreducible ρ
    · exact ⟨V,inferInstance,inferInstance,inferInstance,ρ,ir,by omega,
        IntertwiningMap.id ρ,fun _ _ h => h⟩
    have q : ¬ IsSimpleOrder (Subrepresentation ρ) := ir
    rw [isSimpleOrder_iff] at q
    have nt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
      intro e
      obtain ⟨x,hx⟩ := exists_ne (0:V)
      have h : x ∈ (⊤ : Subrepresentation ρ) := trivial
      rw [←e] at h
      exact hx h
    have ex : ∃ A : Subrepresentation ρ, A ≠ ⊥ ∧ A ≠ ⊤ := by
      by_contra! bad
      exact q ⟨⟨⟨⊥,⊤,nt⟩⟩,fun a => or_iff_not_imp_left.mpr (bad a)⟩
    obtain ⟨A,ha,ht⟩ := ex
    have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨B,hc⟩ := ComplementedLattice.exists_isCompl A
    have hb : B ≠ ⊥ := by intro e; apply ht;simpa [e] using hc.codisjoint.eq_top
    have b := positive B hb
    have s := subrep_isCompl_finrank_add hc
    obtain ⟨W,gw,mw,fw,σ,hir,hp,f,hf⟩ :=
      ih (finrank ℂ A.toSubmodule) (by omega) A.toRepresentation rfl (positive A ha)
    let i : IntertwiningMap A.toRepresentation ρ := ⟨A.toSubmodule.subtype,fun _ => rfl⟩
    exact ⟨W,gw,mw,fw,σ,hir,hp,i.comp f,A.toSubmodule.subtype_injective.comp hf⟩

lemma component {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : IntertwiningMap σ ρ) (hf : Function.Injective f) :
    ∃ (B : Subrepresentation ρ), Nonempty ((σ.prod B.toRepresentation).Equiv ρ) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨B,hc⟩ := ComplementedLattice.exists_isCompl f.range
  obtain ⟨e⟩ := subrep_prod_equiv hc
  let a : W ≃ₗ[ℂ] f.range.toSubmodule := LinearEquiv.ofInjective f.toLinearMap hf
  refine ⟨B,⟨(Representation.Equiv.mk (a.prodCongr (LinearEquiv.refl ℂ B.toSubmodule))
    ?_).trans e⟩⟩
  intro g
  apply LinearMap.ext
  rintro ⟨w,b⟩
  apply Prod.ext
  · apply Subtype.ext
    exact IntertwiningMap.isIntertwining σ ρ f g w
  · rfl

omit [Fintype G] in
lemma pair_char {V W Z : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {τ : Representation ℂ G Z}
    (e : (σ.prod τ).Equiv ρ) :
    ρ.character = σ.character + τ.character ∧
    finrank ℂ V = finrank ℂ W + finrank ℂ Z := by
  rw [←char_iso e,←e.toLinearEquiv.finrank_eq,Module.finrank_prod]
  exact ⟨funext (char_prod_eq σ τ),rfl⟩

end
end Typical

namespace Typical
open Module Representation
noncomputable section

variable {G : Type} [Group G]

lemma times {V W Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    (τ : Representation ℂ G Z) {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) : Nonempty ((τ.prod ρ).Equiv (τ.prod σ)) := by
  refine ⟨Representation.Equiv.mk ((LinearEquiv.refl ℂ Z).prodCongr e.toLinearEquiv) ?_⟩
  intro g
  apply LinearMap.ext
  rintro ⟨z,v⟩
  exact Prod.ext rfl (IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v)

variable [Fintype G]

lemma transfer {V W Z : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {τ : Representation ℂ G Z}
    [IsIrreducible τ] (ht : 0 < finrank ℂ Z)
    (h : ρ.character = σ.character) (f : IntertwiningMap τ ρ) (hf : Function.Injective f) :
    ∃ g : IntertwiningMap τ σ, Function.Injective g := by
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ) |>.mpr (Nat.card_pos (α := G)).ne')
  have : Nontrivial Z := nontrivial_of_finrank_pos ht
  have fn : f ≠ 0 := by
    intro e
    obtain ⟨z,w,n⟩ := exists_pair_ne Z
    exact n (hf (by rw [e];rfl))
  have : Nontrivial (IntertwiningMap τ ρ) := ⟨f,0,fn⟩
  have eq : finrank ℂ (IntertwiningMap τ ρ) = finrank ℂ (IntertwiningMap τ σ) := by
    apply Nat.cast_injective (R := ℂ)
    rw [← card_inv_mul_sum_char_mul_char_eq_finrank,← card_inv_mul_sum_char_mul_char_eq_finrank,h]
  have a : 0 < finrank ℂ (IntertwiningMap τ σ) := eq ▸ finrank_pos
  have : Nontrivial (IntertwiningMap τ σ) := nontrivial_of_finrank_pos a
  obtain ⟨g,hg⟩ := exists_ne (0:IntertwiningMap τ σ)
  exact ⟨g,(IsIrreducible.injective_or_eq_zero g).resolve_right hg⟩

lemma by_character (n : ℕ) :
    ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρ : Representation ℂ G V) (σ : Representation ℂ G W), finrank ℂ V = n →
        ρ.character = σ.character → Nonempty (ρ.Equiv σ) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V W _ _ _ _ _ _ ρ σ hr hc
    by_cases hn : n = 0
    · have h := congrFun hc 1
      rw [char_one,char_one,hr,hn] at h
      have : Subsingleton V := subsingleton_of_finrank_eq_zero (hr.trans hn)
      have : Subsingleton W := subsingleton_of_finrank_eq_zero (Nat.cast_injective (R := ℂ) h.symm)
      exact ⟨Representation.Equiv.mk (LinearEquiv.ofSubsingleton V W)
        (fun g => LinearMap.ext (fun _ => Subsingleton.elim ..))⟩
    obtain ⟨Z,_,_,_,τ,t,hp,f,hf⟩ := part n ρ hr (by omega)
    obtain ⟨g,hg⟩ := transfer hp hc f hf
    obtain ⟨A,⟨e⟩⟩ := component f hf
    obtain ⟨B,⟨j⟩⟩ := component g hg
    obtain ⟨ce,re⟩ := pair_char e
    rw [ce,(pair_char j).1] at hc
    obtain ⟨a⟩ := ih (finrank ℂ A.toSubmodule) (by omega) A.toRepresentation B.toRepresentation
      rfl (add_left_cancel hc)
    obtain ⟨b⟩ := times τ a
    exact ⟨(e.symm.trans b).trans j⟩

end
end Typical

namespace Typical
open Module Representation ConjClasses
noncomputable section

abbrev Irr (G : Type) [Group G] := {f : G → ℂ // ∃ (V : Type) (_ : AddCommGroup V)
    (_ : Module ℂ V) (_ : FiniteDimensional ℂ V) (ρ : Representation ℂ G V),
      IsIrreducible ρ ∧ f = ρ.character}

variable {G : Type} [Group G]

def onClass (f : Irr G) (c : ConjClasses G) : ℂ :=
  f.val (c.exists_rep.choose)

lemma eval (f : Irr G) (x : G) : onClass f (ConjClasses.mk x) = f.val x := by
  obtain ⟨V,_,_,_,ρ,_,e⟩ := f.property
  obtain ⟨h,a⟩ := isConj_iff.mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk x).exists_rep.choose_spec.symm)
  rw [onClass,←a,e]
  exact ρ.char_conj _ _

variable [Fintype G]
open scoped Classical in
lemma ortho (f g : Irr G) :
    (Nat.card G:ℂ)⁻¹ * ∑ x : G, f.val x * g.val x⁻¹ = if f=g then 1 else 0 := by
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ) |>.mpr (Nat.card_pos (α := G)).ne')
  obtain ⟨V,_,_,_,ρ,_,e⟩ := f.property
  obtain ⟨W,_,_,_,σ,_,a⟩ := g.property
  rw [e,a,char_orthonormal]
  have eq : Nonempty (σ.Equiv ρ) ↔ f = g := by
    constructor
    · rintro ⟨i⟩
      apply Subtype.ext
      rw [e,a,char_iso i]
    · intro h
      exact by_character _ σ ρ rfl (by rw [←a,←e,h])
  simp [eq]

lemma indep : LinearIndependent ℂ (onClass (G := G)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc f hf
  have e (x : G) : ∑ i ∈ s, c i * i.val x = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eval,Pi.zero_apply]
      using congrFun hc (ConjClasses.mk x)
  calc
    c f = ∑ i ∈ s, c i * ((Nat.card G:ℂ)⁻¹ * ∑ x : G, i.val x * f.val x⁻¹) := by
      simp_rw [ortho]
      simp [hf]
    _ = (Nat.card G:ℂ)⁻¹ * ∑ x : G, (∑ i ∈ s, c i * i.val x) * f.val x⁻¹ := by
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intros
      ring
    _ = 0 := by simp [e]

lemma class_bound (h : ¬ IsMulCommutative G) : Nat.card (ConjClasses G) ≤ 3*Nat.card G/4 := by
  classical
  have idx : 2 ≤ (Subgroup.center G).index := by
    have nz : 0 < (Subgroup.center G).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    by_contra! bad
    have eq : Subgroup.center G = ⊤ := Subgroup.index_eq_one.mp (by omega)
    exact h ⟨⟨fun x y => Subgroup.mem_center_iff.mp (eq ▸ Subgroup.mem_top y) x⟩⟩
  have z : 2*Nat.card (Subgroup.center G) ≤ Nat.card G :=
    (Nat.mul_le_mul_right _ idx).trans_eq (Subgroup.center G).index_mul_card
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  have c := Group.card_center_add_sum_card_noncenter_eq_card G
  have card : Fintype.card (Subgroup.center G) = Fintype.card ((noncenter G)ᶜ : Set _) :=
    Fintype.card_congr ((mk_bijOn G).equiv _)
  rw [Fintype.card_compl_set] at card
  have bound : ∑ x ∈ (noncenter G).toFinset, 2 ≤
      ∑ x ∈ (noncenter G).toFinset, x.carrier.toFinset.card := by
    apply Finset.sum_le_sum
    intro x hx
    exact Finset.one_lt_card_iff_nontrivial.mpr
      (Set.toFinset_nontrivial.mpr (show x ∈ noncenter G from Set.mem_toFinset.mp hx))
  simp only [Finset.sum_const,smul_eq_mul,Set.toFinset_card] at bound c
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at z ⊢
  omega

lemma irrBound (h : ¬ IsMulCommutative G) :
    Finite (Irr G) ∧ Nat.card (Irr G) ≤ 3*Nat.card G/4 := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  have : Finite (Irr G) := indep.finite
  let _ := Fintype.ofFinite (Irr G)
  refine ⟨this,le_trans ?_ (class_bound h)⟩
  simpa [Nat.card_eq_fintype_card] using (indep (G := G)).fintype_card_le_finrank

end
end Typical

namespace Typical
open Module Representation
noncomputable section

variable {G : Type} [Group G]

def un (f : Option (Irr G)) : G → ℂ := Option.elim f 0 (fun g => g.val)
def decode {n : ℕ} (x : Sym (Option (Irr G)) n) : G → ℂ := (x.val.map un).sum

variable [Fintype G]
lemma encodeStep (n : ℕ) : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), finrank ℂ V = n →
    ∃ l : Multiset (Option (Irr G)), l.card ≤ n ∧ (l.map un).sum = ρ.character := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ h
    by_cases z : n = 0
    · have : Subsingleton V := subsingleton_of_finrank_eq_zero (h.trans z)
      refine ⟨0,by simp,?_⟩
      funext g
      simp [Representation.character,trace_eq_zero_of_subsingleton]
    obtain ⟨W,x,y,m,σ,i,d,f,hf⟩ := part n ρ h (by omega)
    obtain ⟨B,⟨e⟩⟩ := component f hf
    obtain ⟨hc,hr⟩ := pair_char e
    obtain ⟨t,k,eq⟩ := ih (finrank ℂ B.toSubmodule) (by omega) B.toRepresentation rfl
    let a : Irr G := ⟨σ.character,W,x,y,m,σ,i,rfl⟩
    refine ⟨some a ::ₘ t,by rw [Multiset.card_cons];omega,?_⟩
    rw [Multiset.map_cons,Multiset.sum_cons,eq,hc]
    rfl

lemma encode {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (n : ℕ) (h : finrank ℂ V = n) :
    ∃ x : Sym (Option (Irr G)) n, decode x = ρ.character := by
  obtain ⟨l,hl,e⟩ := encodeStep n ρ h
  refine ⟨⟨l + Multiset.replicate (n-l.card) none, by simp [Nat.add_sub_of_le hl]⟩,?_⟩
  change (Multiset.map un (l + Multiset.replicate (n-l.card) none)).sum = ρ.character
  rw [Multiset.map_add,Multiset.sum_add,e,Multiset.map_replicate,Multiset.sum_replicate]
  simp [un]

lemma count_rep {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ι : Type} [Fintype ι] (ρ : ι → Representation ℂ G V)
    (sep : ∀ i j, (ρ i).Equiv (ρ j) → i=j) (nc : ¬ IsMulCommutative G)
    (n : ℕ) (h : finrank ℂ V = n) :
    Fintype.card ι ≤ (3*Nat.card G/4+n).choose n := by
  classical
  obtain ⟨fi,card⟩ := irrBound nc
  let _ := Fintype.ofFinite (Irr G)
  choose k hk using fun i => encode (ρ i) n h
  have hkinj : Function.Injective k := by
    intro i j e
    exact sep i j (by_character _ _ _ h (by rw [←hk i,←hk j,e])).some
  apply (Fintype.card_le_of_injective k hkinj).trans
  rw [Sym.card_sym_eq_choose,Fintype.card_option]
  rw [Nat.card_eq_fintype_card (α := Irr G)] at card
  exact Nat.choose_le_choose _ (by omega)

end
end Typical

namespace Typical
open Module Representation OMA.S_mo_102353
open scoped Matrix.Norms.L2Operator MatrixOrder
noncomputable section
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {d : ℕ}

-- Polar intertwiner adapted from the proof of MO 392733 (PR #265576).
private lemma polar (A : M d) (ha : IsUnit A) :
    ∃ u : U d, ∀ x y : U d, A*x.val = y.val*A → u*x*u⁻¹=y := by
  let S := star A * A
  let P := CFC.sqrt S
  have sq : P * P = S := CFC.sqrt_mul_sqrt_self S (star_mul_self_nonneg _)
  have sa : star P = P := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg S)).star_eq
  have pi : IsUnit P := isUnit_of_mul_isUnit_left
    (show IsUnit (P * P) from sq.symm ▸ ha.star.mul ha)
  have pd := (Matrix.isUnit_iff_isUnit_det P).mp pi
  have inv1 := Matrix.nonsing_inv_mul P pd
  have inv2 := Matrix.mul_nonsing_inv P pd
  have sai : star P⁻¹ = P⁻¹ := by
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose,sa]
  have orth : A * P⁻¹ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [star_mul,sai,mul_assoc,←mul_assoc (star A),show star A * A = P*P from sq.symm,
      mul_assoc P P,inv2,mul_one,inv1]
  let u : U d := ⟨A * P⁻¹,orth⟩
  refine ⟨u,?_⟩
  intro x y e
  have adj : star A * y.val = x.val * star A := by
    have t := congrArg star e
    rw [star_mul,star_mul] at t
    calc
      _ = x.val * (star x.val * star A) * y.val := by
        rw [←mul_assoc,x.property.2,one_mul]
      _ = _ := by rw [t,mul_assoc,mul_assoc,y.property.1,mul_one]
  have sc : Commute S x.val := by
    change star A * A * x.val = x.val * (star A * A)
    rw [mul_assoc,e,←mul_assoc,adj,mul_assoc]
  have pc : Commute P x.val := by
    unfold P
    rw [CFC.sqrt_eq_cfc]
    exact sc.cfc_nnreal _
  have ic : P⁻¹ * x.val = x.val * P⁻¹ := by
    calc
      _ = P⁻¹ * (x.val * P) * P⁻¹ := by rw [mul_assoc,mul_assoc,inv2,mul_one]
      _ = _ := by rw [←pc.eq,←mul_assoc,inv1,one_mul]
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Subtype.ext
  change A * P⁻¹ * x.val = y.val * (A * P⁻¹)
  rw [mul_assoc,ic,←mul_assoc,e,mul_assoc]

def taut {G : Type} [Group G] {H : Subgroup (U d)} (e : G ≃* H) :
    Representation ℂ G (Fin d → ℂ) where
  toFun g := Matrix.toLin' (e g).val.val
  map_one' := by rw [map_one]; exact Matrix.toLin'_one
  map_mul' a b := by rw [map_mul]; exact Matrix.toLin'_mul _ _

lemma of_iso {G : Type} [Group G] {H K : Subgroup (U d)}
    (e : G ≃* H) (j : G ≃* K) (i : (taut e).Equiv (taut j)) : same H K := by
  let A : M d := LinearMap.toMatrix' i.toLinearEquiv.toLinearMap
  let B : M d := LinearMap.toMatrix' i.toLinearEquiv.symm.toLinearMap
  have ma : Matrix.toLin' A = i.toLinearEquiv.toLinearMap :=
    LinearMap.toMatrix'.symm_apply_apply _
  have mb : Matrix.toLin' B = i.toLinearEquiv.symm.toLinearMap :=
    LinearMap.toMatrix'.symm_apply_apply _
  have t : IsUnit A := by
    have e1 : A * B = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul,Matrix.toLin'_one,ma,mb]
      exact LinearMap.ext fun _ => i.toLinearEquiv.apply_symm_apply _
    have e2 : B * A = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul,Matrix.toLin'_one,ma,mb]
      exact LinearMap.ext fun _ => i.toLinearEquiv.symm_apply_apply _
    exact ⟨⟨A,B,e1,e2⟩,rfl⟩
  obtain ⟨u,p⟩ := polar A t
  have q (g : G) : u*(e g).val*u⁻¹ = (j g).val := by
    apply p
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,ma]
    apply LinearMap.ext
    exact fun v => IntertwiningMap.isIntertwining _ _ i.toIntertwiningMap g v
  refine ⟨u,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · obtain ⟨g,hg⟩ := e.surjective ⟨x,hx⟩
    have w := q g
    rw [hg] at w
    exact (show u*x*u⁻¹ = _ from w).symm ▸ (j g).property
  · obtain ⟨g,hg⟩ := j.surjective ⟨_,hx⟩
    have w := q g
    rw [hg] at w
    have ep : (e g).val = x := mul_left_cancel (mul_right_cancel w)
    exact ep ▸ (e g).property

end
end Typical

namespace Typical
open OMA.S_mo_102353
noncomputable section
variable {d : ℕ}

lemma one_type {m : ℕ} {S : Family d} (h : distinct S)
    (props : ∀ G ∈ S, allowed m G ∧ ¬ IsMulCommutative G)
    (T : Subgroup (U d)) (a : ∀ G ∈ S, Nonempty (G ≃* T)) :
    S.card ≤ (3*m/4+d).choose d := by
  classical
  by_cases empty : S = ∅
  · simp [empty]
  obtain ⟨A,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨⟨fi,ord,_⟩,na⟩ := props A ha
  let _ := Fintype.ofFinite A
  let e : ∀ i : S, A ≃* i.val :=
    fun i => (a A ha).some.trans (a _ i.property).some.symm
  have sep : ∀ i j : S, (taut (e i)).Equiv (taut (e j)) → i=j := by
    intro i j b
    exact Subtype.ext (h _ i.property _ j.property (of_iso _ _ b))
  have bound := count_rep (fun i => taut (e i)) sep na d (by simp)
  rw [ord] at bound
  simpa using bound

lemma upper {m : ℕ} {R S : Family d} (h : pool m R S) :
    S.card ≤ R.card * (3*m/4+d).choose d := by
  classical
  let f := fun H : Subgroup (U d) => S.filter (fun G : Subgroup (U d) => Nonempty (G ≃* H))
  have sub : S ⊆ R.biUnion f := by
    intro G hg
    obtain ⟨H,u,b⟩ := (h.2 _ hg).2.2
    exact Finset.mem_biUnion.mpr ⟨H,u,Finset.mem_filter.mpr ⟨hg,b⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le_card_mul
  intro H _
  have s := Finset.filter_subset (fun G : Subgroup (U d) => Nonempty (G ≃* H)) S
  exact one_type (fun A a B b => h.1 A (s a) B (s b))
    (fun G g => ⟨(h.2 G (s g)).1,(h.2 G (s g)).2.1⟩) H
      (fun _ g => (Finset.mem_filter.mp g).2)

lemma same_flip {G H : Subgroup (U d)} (h : same G H) : same H G := by
  obtain ⟨u,e⟩ := h
  refine ⟨u⁻¹,fun x => ?_⟩
  rw [e,show u*(u⁻¹*x*(u⁻¹)⁻¹)*u⁻¹ = x by group]

lemma net (S : Family d) :
    ∃ C : Family d, C ⊆ S ∧ distinct C ∧ ∀ G ∈ S, ∃ H ∈ C, same G H := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [distinct],by simp⟩
  | @insert A S ha ih =>
    obtain ⟨C,sub,sep,cov⟩ := ih
    by_cases p : ∃ H ∈ C, same A H
    · exact ⟨C,sub.trans (Finset.subset_insert _ _),sep,fun G g => by
        rcases Finset.mem_insert.mp g with rfl|e
        · exact p
        · exact cov _ e⟩
    refine ⟨insert A C,Finset.insert_subset_insert A sub,?_,?_⟩
    · intro G g H k e
      rcases Finset.mem_insert.mp g with rfl|gg <;> rcases Finset.mem_insert.mp k with rfl|kk
      · rfl
      · exact (p ⟨_,kk,e⟩).elim
      · exact (p ⟨_,gg,same_flip e⟩).elim
      · exact sep _ gg _ kk e
    · intro G g
      rcases Finset.mem_insert.mp g with rfl|g
      · exact ⟨_,Finset.mem_insert_self ..,1,by simp⟩
      obtain ⟨H,k,e⟩ := cov _ g
      exact ⟨H,Finset.mem_insert_of_mem k,e⟩

end
end Typical

namespace Typical
open OMA.S_mo_102353 Complex
open scoped ComplexConjugate Classical
noncomputable section

def eigen {d : ℕ} (u : U d) := u.val.charpoly.roots.toFinset

lemma eigen_card {d : ℕ} (u : U d) : (eigen u).card ≤ d := by
  unfold eigen
  apply (Multiset.toFinset_card_le _).trans
  exact (Polynomial.card_roots' _).trans_eq (by simp)

lemma eigen_change {d : ℕ} (u g : U d) : eigen (u*g*u⁻¹) = eigen g := by
  have e : ((u*g*u⁻¹).val).charpoly = g.val.charpoly := by
    change (u.val * g.val * star u.val).charpoly = _
    rw [Matrix.charpoly_mul_comm,←mul_assoc,u.property.1,one_mul]
  rw [eigen,eigen,e]

lemma eigen_diag {d : ℕ} {u : U d} {v : Fin d → ℂ} (e : u.val = Matrix.diagonal v)
    (i : Fin d) : v i ∈ eigen u := by
  rw [eigen,Multiset.mem_toFinset,Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    e,Matrix.charpoly_diagonal]
  change Polynomial.eval (v i) _ = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

def detHom (d : ℕ) : U d →* ℂ :=
  { toFun u := u.val.det
    map_one' := Matrix.det_one
    map_mul' g h := Matrix.det_mul g.val h.val }

lemma diag_mem {m d : ℕ} (hm : 0 < m)
    {v : Fin d → ℂ} (h : ∀ i, v i ^ m = 1) :
    Matrix.diagonal v ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  have e : (fun i => v i * (star v) i) = fun _ => 1 := by
    funext i
    change v i * conj (v i) = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one (h i) hm.ne']
    norm_num
  rw [e,Matrix.diagonal_one]

lemma order_diag {m d : ℕ} (hm : 0 < m)
    {u : U d} {v : Fin d → ℂ} (e : u.val = Matrix.diagonal v)
    (h : ∀ i, v i ^ m = 1) {i : Fin d} (p : IsPrimitiveRoot (v i) m) : orderOf u = m := by
  have g (k : ℕ) : (u^k).val = Matrix.diagonal (v^k) := by
    have a : (u^k).val = u.val^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,pow_succ,←ih]
        rfl
    rw [a,e,Matrix.diagonal_pow]
  rw [orderOf_eq_iff hm]
  constructor
  · apply Subtype.ext
    rw [g,show v^m = (fun _ => 1) by exact funext h,Matrix.diagonal_one]
    rfl
  · intro k l a eq
    have id := g k
    rw [eq] at id
    have x : v i ^ k = 1 := by
      change (v^k) i = 1
      rw [←Matrix.diagonal_apply_eq (v^k) i,←id]
      simp
    exact (not_le_of_gt l) (Nat.le_of_dvd a (p.dvd_of_pow_eq_one _ x))

lemma gen {n m : ℕ} (hm : 0 < m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ m)
    (s : Finset ℂ) (hs : s ∈ (Polynomial.nthRootsFinset m (1:ℂ)).powersetCard n) :
    ∃ u : U (n+2), allowed m (Subgroup.zpowers u) ∧ s ⊆ eigen u := by
  obtain ⟨sub,count⟩ := Finset.mem_powersetCard.mp hs
  let e : Fin n ≃ s := (Finset.equivFinOfCardEq count).symm
  let x : Fin n → ℂ := fun i => (e i).val
  let t := ζ * ∏ i, x i
  have hx (i : Fin n) : x i ^ m = 1 :=
    (Polynomial.mem_nthRootsFinset hm 1).mp (sub (e i).property)
  have tm : t^m = 1 := by
    unfold t
    rw [mul_pow,hz.pow_eq_one,←Finset.prod_pow]
    simp [hx]
  have nt : t ≠ 0 := by intro q;rw [q,zero_pow hm.ne'] at tm;exact zero_ne_one tm
  let v : Fin (n+2) → ℂ := Fin.cons (α := fun _ => ℂ) ζ
    (Fin.cons (α := fun _ => ℂ) t⁻¹ x)
  have h (i : Fin (n+2)) : v i ^ m = 1 := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simpa [v] using hz.pow_eq_one
    · simp [v,inv_pow,tm]
    · simp [v,hx]
  let u : U (n+2) := ⟨_,diag_mem hm h⟩
  have a : u.val = Matrix.diagonal v := rfl
  have o := order_diag hm a h (i := 0) (by simpa [v] using hz)
  have m1 : Nat.card (Subgroup.zpowers u) = m := (Nat.card_zpowers u).trans o
  have dc : (detHom _ u) = 1 := by
    change u.val.det = 1
    rw [a,Matrix.det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [v,Fin.cons_zero,Fin.cons_succ]
    rw [mul_left_comm,show ζ*(∏ i, x i) = t from rfl,inv_mul_cancel₀ nt]
  have dg : Subgroup.zpowers u ≤ (detHom _).ker := Subgroup.zpowers_le.mpr dc
  refine ⟨u,⟨Nat.finite_of_card_ne_zero (m1.symm ▸ hm.ne'),m1,fun _ g => dg g⟩,?_⟩
  intro z hz'
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hz'⟩
  simpa [v,x,hi] using eigen_diag a i.succ.succ

end
end Typical

namespace Typical
open OMA.S_mo_102353
open scoped Classical
noncomputable section

lemma budget {n m : ℕ} (H : Subgroup (U (n+2))) (p : allowed m H) :
    ∃ D : Finset (Finset ℂ), D.card ≤ m * (n+2).choose 2 ∧
      ∀ (u : U (n+2)) (s : Finset ℂ), same (Subgroup.zpowers u) H →
        s.card = n → s ⊆ eigen u → s ∈ D := by
  have : Finite H := p.1
  let _ := Fintype.ofFinite H
  let f (g : H) := (eigen g.val).powersetCard n
  refine ⟨Finset.univ.biUnion f,?_,?_⟩
  · have k : (Finset.univ : Finset H).card = m := by
      rw [Finset.card_univ,←Nat.card_eq_fintype_card,p.2.1]
    rw [←k]
    apply Finset.card_biUnion_le_card_mul
    intro g _
    unfold f
    rw [Finset.card_powersetCard]
    apply (Nat.choose_le_choose n (eigen_card g.val)).trans_eq
    simpa using (Nat.choose_symm (show 2 ≤ n+2 by omega))
  · rintro u s ⟨x,h⟩ hs sub
    have hg := (h u).mp (Subgroup.mem_zpowers u)
    refine Finset.mem_biUnion.mpr ⟨⟨_,hg⟩,Finset.mem_univ _,Finset.mem_powersetCard.mpr ⟨?_,hs⟩⟩
    change s ⊆ eigen (x*u*x⁻¹)
    rwa [eigen_change]

lemma lower (n m : ℕ) (hm : 0 < m) :
    ∃ C : Family (n+2), cyclic m C ∧ m.choose n ≤ C.card * m * (n+2).choose 2 := by
  let hz := Complex.isPrimitiveRoot_exp m hm.ne'
  let T := (Polynomial.nthRootsFinset m (1:ℂ)).powersetCard n
  have size : T.card = m.choose n := by
    unfold T
    rw [Finset.card_powersetCard,hz.card_nthRootsFinset]
  choose u hu using fun s : T => gen hm hz s.val s.property
  let F := Finset.univ.image (fun s : T => Subgroup.zpowers (u s))
  obtain ⟨C,sub,sep,cov⟩ := net F
  have c : cyclic m C := by
    refine ⟨sep,fun G g => ?_⟩
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (sub g)
    exact ⟨(hu s).1,Subgroup.isCyclic_zpowers (u s)⟩
  choose D hd using fun H : C => budget H.val (c.2 _ H.property).1
  have cover : T ⊆ Finset.univ.biUnion D := by
    intro s hs
    let t : T := ⟨s,hs⟩
    have k : Subgroup.zpowers (u t) ∈ F :=
      Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
    obtain ⟨H,h,e⟩ := cov _ k
    exact Finset.mem_biUnion.mpr ⟨⟨_,h⟩,Finset.mem_univ _,
      (hd ⟨_,h⟩).2 _ _ e (Finset.mem_powersetCard.mp hs).2 (hu t).2⟩
  refine ⟨C,c,?_⟩
  rw [←size,mul_assoc]
  apply (Finset.card_le_card cover).trans
  simpa using (Finset.univ.card_biUnion_le_card_mul D (m * (n+2).choose 2)
    (fun H _ => (hd H).1))

end
end Typical

namespace Typical
open OMA.S_mo_102353 Filter
open scoped Topology
noncomputable section

lemma growth (n a m : ℕ) (h : 5*a ≤ 4*m) :
    5^n * a.choose n ≤ 4^n * m.choose n := by
  have x : 5^n * a.descFactorial n ≤ 4^n * m.descFactorial n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,Nat.descFactorial_succ,Nat.descFactorial_succ]
      have b : 5*(a-n) ≤ 4*(m-n) := by omega
      exact (show 5^n*5*((a-n)*a.descFactorial n) = 5*(a-n)*(5^n*a.descFactorial n) by ring).le.trans
        ((Nat.mul_le_mul b ih).trans_eq (by ring))
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm,mul_left_comm (4^n)] at x
  exact Nat.le_of_mul_le_mul_left x (Nat.factorial_pos _)

lemma step_choose (a n m : ℕ) (h : a ≤ m) :
    a.choose (n+1) ≤ a.choose n * m := by
  calc
    _ ≤ a.choose (n+1)*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = a.choose n*(a-n) := Nat.choose_succ_right_eq ..
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

lemma compare (n m : ℕ) (hm : 20*(n+2) ≤ m)
    {C R S : Family (n+2)} (l : m.choose n ≤ C.card * m * (n+2).choose 2)
    (s : pool m R S) :
    5^n * S.card ≤ 4^n * m^3 * (n+2).choose 2 * R.card * C.card := by
  let a := 3*m/4 + (n+2)
  have am : a ≤ m := by unfold a; omega
  have ae : 5*a ≤ 4*m := by unfold a; omega
  have x : a.choose (n+2) ≤ (a.choose n*m)*m :=
    (step_choose _ _ _ am).trans (Nat.mul_le_mul_right m (step_choose _ _ _ am))
  calc
    _ ≤ 5^n * (R.card * ((a.choose n*m)*m)) :=
      Nat.mul_le_mul_left _ ((upper s).trans (Nat.mul_le_mul_left _ x))
    _ = (5^n*a.choose n)*R.card*m^2 := by ring
    _ ≤ (4^n*(C.card*m*(n+2).choose 2))*R.card*m^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((growth n a m ae).trans (Nat.mul_le_mul_left _ l)))
    _ = _ := by ring

lemma cutoff (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, k*(n+2)^11 * 9^n ≤ 10^n := by
  have a := tendsto_pow_const_mul_const_pow_of_lt_one 11
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)
  have b := a.const_mul ((k:ℝ)*3^11)
  rw [mul_zero] at b
  obtain ⟨n₀,h⟩ := eventually_atTop.1
    ((b.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).and (eventually_ge_atTop 1))
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨l,g⟩ := h n hn
  change (k:ℝ)*3^11*((n:ℝ)^11*(9/10)^n) < 1 at l
  have e : k*(3*n)^11 * 9^n ≤ 10^n := by
    have t : (k:ℝ)*(3*(n:ℝ))^11 * 9^n ≤ 10^n := by
      rw [div_pow] at l
      field_simp at l
      linarith only [l]
    exact_mod_cast t
  exact (Nat.mul_le_mul_right (9^n) (Nat.mul_le_mul_left k
    (Nat.pow_le_pow_left (show n+2 ≤ 3*n by omega) 11))).trans e

lemma consequence {n m k : ℕ} (hm : m ≤ (n+2)^3)
    (h : k*(n+2)^11 * 9^n ≤ 10^n)
    {C R S : Family (n+2)} (hr : 8^n * R.card ≤ 9^n)
    (e : 5^n * S.card ≤ 4^n * m^3 * (n+2).choose 2 * R.card * C.card) :
    k*S.card ≤ C.card := by
  have a : m^3 * (n+2).choose 2 ≤ (n+2)^11 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left hm 3) (Nat.choose_le_pow _ _)).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 5^n * 8^n)
  calc
    _ = k*8^n*(5^n*S.card) := by ring
    _ ≤ k*8^n*(4^n*m^3*(n+2).choose 2*R.card*C.card) := Nat.mul_le_mul_left _ e
    _ = 4^n*(k*(m^3*(n+2).choose 2)*(8^n*R.card))*C.card := by ring
    _ ≤ 4^n*10^n*C.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul (Nat.mul_le_mul_left k a) hr).trans h))
    _ = _ := by rw [←mul_pow,← mul_pow (5:ℕ)];norm_num

end
end Typical

namespace Typical
open OMA.S_mo_102353 Filter
open scoped Classical Topology
noncomputable section

variable {G : Type} [CommGroup G] {r : ℕ}

def cube (a : Fin r → G) (j : ℕ) : Finset G :=
  Finset.univ.image (fun u : Fin r → Fin (j+1) => ∏ i, a i ^ (u i).val)

lemma cube_card (a : Fin r → G) (j : ℕ) : (cube a j).card ≤ (j+1)^r := by
  unfold cube
  apply Finset.card_image_le.trans
  simp

lemma translate_cube (a : Fin r → G) (j : ℕ) (u : Fin r → Fin (j+1)) (b : Fin r → ℕ)
    (h : ∀ i, b i ≤ 1) :
    (∏ i, a i ^ b i) * (∏ i, a i ^ (u i).val) ∈ cube a (j+1) := by
  let w : Fin r → Fin (j+1+1) := fun i => ⟨b i + (u i).val,by have := h i;omega⟩
  exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,by simp [w,pow_add,Finset.prod_mul_distrib]⟩

lemma slow {q : ℝ} (hq : 1 < q) (ex : expands G r q) (t : ℕ)
    (big : 2*(t+1)^r ≤ Nat.card G) :
    q^t ≤ ((t:ℝ)+1)^r := by
  obtain ⟨a,h⟩ := ex
  have b (j : ℕ) (hj : j ≤ t) : q^j ≤ ((cube a j).card:ℝ) := by
    induction j with
    | zero =>
      rw [pow_zero]
      have p : (cube a 0).Nonempty := Finset.univ_nonempty.image _
      exact_mod_cast Finset.card_pos.mpr p
    | succ j ih =>
      have m : 2*(cube a j).card ≤ Nat.card G :=
        (Nat.mul_le_mul_left _ ((cube_card a j).trans
          (Nat.pow_le_pow_left (by omega : j+1 ≤ t+1) r))).trans big
      have l : cube a j ⊆ cube a (j+1) := by
        intro x hx
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
        simpa using translate_cube a j u (fun _ => 0) (by simp)
      have g (i : Fin r) (x : G) (hx : x ∈ cube a j) : a i*x ∈ cube a (j+1) := by
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
        simpa using translate_cube a j u (fun k => if i=k then 1 else 0) (by intro k;split <;> simp)
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ q)).trans (h _ _ m l g)
  apply (b t le_rfl).trans
  exact_mod_cast cube_card a t

lemma horizon (r : ℕ) (q : ℝ) (hq : 1 < q) :
    ∃ t : ℕ, ((t:ℝ)+1)^r < q^t := by
  have qp : 0 < q := by linarith
  have a := tendsto_pow_const_mul_const_pow_of_lt_one r (inv_nonneg.mpr qp.le) (inv_lt_one_of_one_lt₀ hq)
  have b := a.const_mul ((2:ℝ)^r)
  rw [mul_zero] at b
  obtain ⟨t,h,u⟩ := ((b.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).and
    (eventually_ge_atTop 1)).exists
  change (2:ℝ)^r*((t:ℝ)^r*(q⁻¹)^t) < 1 at h
  rw [← mul_assoc,←mul_pow,inv_pow,←div_eq_mul_inv,div_lt_one (by positivity)] at h
  refine ⟨t,lt_of_le_of_lt ?_ h⟩
  have m : (1:ℝ) ≤ t := by exact_mod_cast u
  gcongr
  linarith

lemma fast (r : ℕ) (q : ℝ) (hq : 1 < q) :
    ∃ m₀ : ℕ, ∀ N m : ℕ, m₀ ≤ m →
      ∀ R S : Family N, distinct S →
      (∀ H ∈ S, allowed m H ∧ expands H r q ∧ ∃ T ∈ R, Nonempty (H ≃* T)) →
      pool m R S := by
  obtain ⟨t,ht⟩ := horizon r q hq
  refine ⟨2*(t+1)^r,fun N m hm R S sep h => ⟨sep,?_⟩⟩
  intro H e
  obtain ⟨p,a,l⟩ := h H e
  refine ⟨p,?_,l⟩
  intro nc
  let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := fun _ _ => mul_comm' .. }
  exact (not_le_of_gt ht) (slow hq a t (by rw [p.2.1];exact hm))

end
end Typical

open Typical OMA.S_mo_102353

theorem OMA.solution : type_of% @OMA.S_mo_102353.main := by
  constructor
  · intro n m hm
    obtain ⟨C,p,e⟩ := lower n m (by omega)
    exact ⟨C,p,e,fun _ _ h => ⟨upper h,Typical.compare n m hm e h⟩⟩
  · refine ⟨?_,Typical.fast⟩
    intro k
    obtain ⟨n₀,h⟩ := cutoff k
    refine ⟨n₀,?_⟩
    intro n hn m hm ma
    obtain ⟨C,p,e⟩ := lower n m (by omega)
    have cp : 0 < C.card := by
      by_contra! w
      have j : 0 < m.choose n := Nat.choose_pos (by omega)
      rw [Nat.eq_zero_of_le_zero w,zero_mul,zero_mul] at e
      omega
    refine ⟨C,p,Finset.card_pos.mp cp,fun R S s r => ?_⟩
    exact consequence ma (h n hn) r (Typical.compare n m hm e s)
