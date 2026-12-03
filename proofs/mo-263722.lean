import OMAStatements.S_mo_263722

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

namespace OMA.P_mo_263722

abbrev R : Type 0 := ℕ → ZMod 2
abbrev RCat : CommRingCat.{0} := CommRingCat.of R
noncomputable abbrev X : Scheme.{0} := Spec RCat
def e (n : ℕ) : R := Pi.single n 1

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
lemma zmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

lemma e_mul_self (n : ℕ) : e n * e n = e n := by ext k; by_cases h : k = n <;> simp [e, Pi.mul_apply, h]

lemma r_mul_e (r : R) (n : ℕ) : r * e n = if r n = 0 then 0 else e n := by
  ext k; by_cases hk : k = n
  · subst hk; rcases zmod2_cases (r k) with h | h <;> simp [e, h, Pi.mul_apply]
  · split_ifs <;> simp [e, hk, Pi.mul_apply]

noncomputable def V : Opens (PrimeSpectrum R) := ⨆ n : ℕ, PrimeSpectrum.basicOpen (e n)
lemma mem_V_iff {x : PrimeSpectrum R} : x ∈ V ↔ ∃ n : ℕ, e n ∉ x.asIdeal := by simp [V]

lemma exists_not_mem_V : ∃ p : PrimeSpectrum R, p ∉ V := by
  let I : Ideal R := Ideal.span (Set.range e)
  have h1 : (1 : R) ∉ I := by
    intro h; rw [Finsupp.mem_span_range_iff_exists_finsupp] at h; obtain ⟨c, hc⟩ := h
    have hN := congr_fun hc (c.support.sup id + 1)
    rw [Finsupp.sum, Finset.sum_apply, Finset.sum_eq_zero] at hN
    · simp at hN
    · intro k hk; change (c k * e k) (c.support.sup id + 1) = 0
      have hne : c.support.sup id + 1 ≠ k := Nat.ne_of_gt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
      rw [Pi.mul_apply, e, Pi.single_eq_of_ne hne, mul_zero]
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I ((Ideal.ne_top_iff_one I).mpr h1)
  refine ⟨⟨m, hm.isPrime⟩, fun hp => ?_⟩
  rw [mem_V_iff] at hp; obtain ⟨n, hn⟩ := hp; exact hn (hIm (Ideal.subset_span ⟨n, rfl⟩))

lemma exists_mem_inter_V {p : PrimeSpectrum R} {U : Opens (PrimeSpectrum R)} (hp : p ∈ U) :
    ∃ q ∈ U, q ∈ V := by
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hpr, hrU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp U.isOpen
  have hr0 : r ≠ 0 := fun h => by subst h; simp at hpr
  obtain ⟨n, hn⟩ := Function.ne_iff.mp hr0
  let q : PrimeSpectrum R := ⟨RingHom.ker (Pi.evalRingHom (fun _ => ZMod 2) n), RingHom.ker_isPrime _⟩
  refine ⟨q, hrU ?_, mem_V_iff.mpr ⟨n, ?_⟩⟩
  · simpa [PrimeSpectrum.mem_basicOpen, q] using hn
  · simp [q, e]

noncomputable def E0 : TopCat.Presheaf (Type 0) X where
  obj U := PLift (U.unop ≤ V)
  map i := TypeCat.ofHom fun x => ⟨i.unop.le.trans x.down⟩

lemma E0_isSheaf : E0.IsSheaf := by
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ fun {ι} U sf _ => ?_
  dsimp [E0]; refine ⟨⟨iSup_le fun i => (sf i).down⟩, fun _ => rfl, fun _ _ => rfl⟩

noncomputable def E : TopCat.Sheaf (Type 0) X := ⟨E0, E0_isSheaf⟩

lemma not_locallyConstant : ¬ OMA.S_mo_263722.IsLocallyConstantSheaf X E := by
  intro hloc; obtain ⟨pInf, hpV⟩ := exists_not_mem_V; obtain ⟨U, hpU, hconst⟩ := hloc pInf
  obtain ⟨q, hqU, hqV⟩ := exists_mem_inter_V hpU
  let inc : TopCat.of U ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let Fsh := (TopCat.Sheaf.pullback (Type 0) inc).obj E
  obtain ⟨S, ⟨iso⟩⟩ := hconst.mem_essImage
  have hstalk_iff : ∀ u : TopCat.of U, Nonempty (TopCat.Presheaf.stalk Fsh.obj u) ↔ Nonempty S := fun u => by
    let G' : TopCat.Presheaf (Type 0) (TopCat.of U) := (Functor.const (Opens ↑(TopCat.of U))ᵒᵖ).obj S
    have i1 := (TopCat.Presheaf.stalkFunctor (Type 0) u).mapIso ((TopCat.Sheaf.forget _ _).mapIso iso.symm)
    have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso u (Type 0) G'
    have i2 := (asIso ((TopCat.Presheaf.stalkFunctor (Type 0) u).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology ↑(TopCat.of U)) G'))).symm
    refine ⟨fun ⟨t⟩ => ?_, fun ⟨s⟩ => ?_⟩
    · obtain ⟨_, _, s, _⟩ := TopCat.Presheaf.exists_germ_eq G' (i2.hom (i1.hom t)); exact ⟨s⟩
    · exact ⟨i1.inv (i2.inv (TopCat.Presheaf.germ G' ⊤ u trivial s))⟩
  have hpull_iff : ∀ u : TopCat.of U, Nonempty (TopCat.Presheaf.stalk Fsh.obj u) ↔ Nonempty (TopCat.Presheaf.stalk E.obj (inc u)) := fun u => by
    let P' : TopCat.Presheaf (Type 0) (TopCat.of U) := (TopCat.Presheaf.pullback (Type 0) inc).obj E.obj
    have i1 := (TopCat.Presheaf.stalkFunctor (Type 0) u).mapIso ((TopCat.Sheaf.forget _ _).mapIso ((TopCat.Sheaf.pullbackIso (Type 0) inc).app E))
    have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso u (Type 0) P'
    have i2 := (asIso ((TopCat.Presheaf.stalkFunctor (Type 0) u).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology ↑(TopCat.of U)) P'))).symm
    let eTot := i1 ≪≫ i2 ≪≫ (TopCat.Presheaf.stalkPullbackIso (Type 0) inc E.obj u).symm
    exact ⟨fun ⟨t⟩ => ⟨eTot.hom t⟩, fun ⟨t⟩ => ⟨eTot.inv t⟩⟩
  have hqS : Nonempty S := (hstalk_iff ⟨q, hqU⟩).mp ((hpull_iff ⟨q, hqU⟩).mpr ⟨TopCat.Presheaf.germ E.obj V q hqV ⟨le_rfl⟩⟩)
  obtain ⟨z⟩ := (hpull_iff ⟨pInf, hpU⟩).mp ((hstalk_iff ⟨pInf, hpU⟩).mpr hqS)
  obtain ⟨W, hpW, s, _⟩ := TopCat.Presheaf.exists_germ_eq E.obj z
  exact hpV (s.down hpW)

noncomputable abbrev F : (Spec RCat).Modules := OMA.S_mo_263722.freeModule X E
noncomputable abbrev P : X.PresheafOfModules := PresheafOfModules.freeObj (R := X.ringCatSheaf.obj) E.obj
noncomputable abbrev toF : P ⟶ F.val :=
  PresheafOfModules.toSheafify (𝟙 X.ringCatSheaf.obj) (CategoryTheory.toSheafify _ P.presheaf)

noncomputable def Dn (n : ℕ) : (Spec RCat).Opens := PrimeSpectrum.basicOpen (e n)
noncomputable def Dn' (n : ℕ) : (Spec RCat).Opens := PrimeSpectrum.basicOpen (1 - e n)
lemma Dn_le_V (n : ℕ) : (Dn n : Opens (PrimeSpectrum R)) ≤ V := le_iSup (fun n => PrimeSpectrum.basicOpen (e n)) n

lemma Dn_sup_Dn' (n : ℕ) : Dn n ⊔ Dn' n = ⊤ := by
  rw [eq_top_iff]; intro x _; by_cases h : e n ∈ x.asIdeal
  · refine Opens.mem_sup.mpr (Or.inr ?_)
    change 1 - e n ∉ x.asIdeal; intro h1
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using Ideal.add_mem _ h h1) isUnit_one)
  · exact Opens.mem_sup.mpr (Or.inl h)

lemma Dn_inf_Dn' (n : ℕ) : Dn n ⊓ Dn' n = ⊥ := by
  change PrimeSpectrum.basicOpen (e n) ⊓ PrimeSpectrum.basicOpen (1 - e n) = ⊥
  rw [← PrimeSpectrum.basicOpen_mul, mul_sub, mul_one, e_mul_self, sub_self, PrimeSpectrum.basicOpen_zero]

lemma subsingleton_of_eq_bot {A : TopCat.Presheaf AddCommGrpCat X} (hA : A.IsSheaf) {U : Opens X} (hU : U = ⊥) :
    Subsingleton (A.obj (.op U)) := ⟨fun s t => by
  subst hU
  have heq : (⊥ : Opens X) = ⨆ i : Empty, (Empty.elim i : Opens X) := by ext; simp
  obtain ⟨_, _, hu⟩ := hA.isSheafUniqueGluing (Empty.elim : Empty → Opens X) (fun i => Empty.elim i) (fun i => Empty.elim i)
  let s' := A.map (eqToHom heq.symm).op s; let t' := A.map (eqToHom heq.symm).op t
  have hst : s' = t' := (hu s' fun i => Empty.elim i).trans (hu t' fun i => Empty.elim i).symm
  simpa [s', t', ← ConcreteCategory.comp_apply, ← Functor.map_comp] using congr_arg (A.map (eqToHom heq).op) hst⟩

noncomputable def u0 (n : ℕ) : P.presheaf.obj (.op (Dn n)) := ModuleCat.freeMk (⟨Dn_le_V n⟩ : PLift ((Dn n : Opens (PrimeSpectrum R)) ≤ V))
noncomputable def u (n : ℕ) : Γ(F, Dn n) := (toF.app (.op (Dn n))).hom (u0 n)
noncomputable def cov (n : ℕ) : Fin 2 → (Spec RCat).Opens := ![Dn n, Dn' n]
lemma iSup_cov_eq_top (n : ℕ) : (⨆ i, cov n i) = ⊤ := by
  apply le_antisymm le_top; rw [show (⊤ : (Spec RCat).Opens) = Dn n ⊔ Dn' n from (Dn_sup_Dn' n).symm]
  exact sup_le (le_iSup (cov n) 0) (le_iSup (cov n) 1)

noncomputable def snData (n : ℕ) :
    { s : Γ(F, (⊤ : (Spec RCat).Opens)) //
      F.presheaf.map (homOfLE le_top : Dn n ⟶ ⊤).op s = u n ∧
      F.presheaf.map (homOfLE le_top : Dn' n ⟶ ⊤).op s = 0 } := by
  let sf : ∀ i : Fin 2, F.presheaf.obj (.op (cov n i)) := fun i => match i with | 0 => u n | 1 => 0
  have hcmp : TopCat.Presheaf.IsCompatible F.presheaf (cov n) sf := fun i j => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact @Subsingleton.elim _ (subsingleton_of_eq_bot F.isSheaf (U := cov n 0 ⊓ cov n 1) (Dn_inf_Dn' n)) _ _
    · exact @Subsingleton.elim _ (subsingleton_of_eq_bot F.isSheaf (U := cov n 1 ⊓ cov n 0)
        (by change Dn' n ⊓ Dn n = ⊥; rw [inf_comm]; exact Dn_inf_Dn' n)) _ _
    · rfl
  have h := F.isSheaf.isSheafUniqueGluing (cov n) sf hcmp
  let sTop : Γ(F, (⊤ : (Spec RCat).Opens)) := F.presheaf.map (eqToHom (iSup_cov_eq_top n).symm).op h.choose
  have hres : ∀ i : Fin 2, F.presheaf.map (homOfLE le_top : cov n i ⟶ ⊤).op sTop = sf i := fun i => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; exact h.choose_spec.1 i
  exact ⟨sTop, hres 0, hres 1⟩

noncomputable def sn (n : ℕ) : Γ(F, (⊤ : (Spec RCat).Opens)) := (snData n).1

noncomputable local instance instModF (U : (Spec RCat).Opens) : Module R Γ(F, U) :=
  Module.compHom _ (((Spec RCat).presheaf.map U.leTop.op).hom.comp (Scheme.ΓSpecIso RCat).inv.hom)

lemma map_smul_F {U V : (Spec RCat).Opens} (i : V ⟶ U) (r : R) (x : Γ(F, U)) :
    F.presheaf.map i.op (r • x) = r • F.presheaf.map i.op x := by
  change F.presheaf.map i.op ((((Spec RCat).presheaf.map U.leTop.op) ((Scheme.ΓSpecIso RCat).inv r)) • x) = _
  rw [F.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl

lemma eq_zero_of_res_cov (n : ℕ) (x : Γ(F, (⊤ : (Spec RCat).Opens)))
    (h0 : F.presheaf.map (homOfLE le_top : Dn n ⟶ ⊤).op x = 0)
    (h1 : F.presheaf.map (homOfLE le_top : Dn' n ⟶ ⊤).op x = 0) : x = 0 := by
  obtain ⟨_, _, huniq⟩ := F.isSheaf.isSheafUniqueGluing (cov n) (fun _ => 0) (fun _ _ => by simp)
  let x' := F.presheaf.map (eqToHom (iSup_cov_eq_top n)).op x
  have hx' : ∀ i : Fin 2, F.presheaf.map (homOfLE (le_iSup (cov n) i)).op x' = 0 := fun i => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; fin_cases i <;> [exact h0; exact h1]
  have hz' : ∀ i : Fin 2, F.presheaf.map (homOfLE (le_iSup (cov n) i)).op (0 : F.presheaf.obj (.op (⨆ i, cov n i))) = 0 := fun _ => by simp
  have heq : x' = 0 := (huniq x' hx').trans (huniq 0 hz').symm
  simpa [x', ← ConcreteCategory.comp_apply, ← Functor.map_comp] using congr_arg (F.presheaf.map (eqToHom (iSup_cov_eq_top n).symm).op) heq

lemma one_sub_e_smul_sn (n : ℕ) : (1 - e n) • sn n = 0 := by
  have h0 : (1 - e n) • u n = 0 := by
    apply Scheme.Modules.isSMulRegular_of_le_basicOpen (M := F) (U := Dn n) (f := e n) le_rfl
    change e n • ((1 - e n) • u n) = e n • 0
    rw [← mul_smul, mul_sub, mul_one, e_mul_self, sub_self, zero_smul, smul_zero]
  refine eq_zero_of_res_cov n _ ?_ ?_
  · rw [map_smul_F, sn, (snData n).2.1, h0]
  · rw [map_smul_F, sn, (snData n).2.2, smul_zero]

lemma r_smul_sn (r : R) (n : ℕ) : r • sn n = if r n = 0 then 0 else sn n := by
  have he : e n • sn n = sn n := by have h := one_sub_e_smul_sn n; rw [sub_smul, one_smul, sub_eq_zero] at h; exact h.symm
  calc r • sn n = r • (e n • sn n) := by rw [he]
    _ = (r * e n) • sn n := by rw [← mul_smul]
    _ = (if r n = 0 then 0 else e n) • sn n := by rw [r_mul_e]
    _ = if r n = 0 then 0 else sn n := by split_ifs <;> simp [he]

lemma two_smul_F (x : Γ(F, (⊤ : (Spec RCat).Opens))) : x + x = 0 := by
  have h2 : (2 : R) = 0 := by ext k; exact (by decide : (2 : ZMod 2) = 0)
  calc x + x = (2 : ℕ) • x := (two_nsmul x).symm
    _ = ((2 : ℕ) : R) • x := (Nat.cast_smul_eq_nsmul R 2 x).symm
    _ = (0 : R) • x := by rw [Nat.cast_ofNat, h2]
    _ = 0 := zero_smul R x

noncomputable def M : Ideal R := Ideal.span (Set.range e)

lemma mem_M_finite (m : M) : (Function.support m.1).Finite := by
  have hm : m.1 ∈ Ideal.span (Set.range e) := m.2
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm; obtain ⟨c, hc⟩ := hm
  refine c.support.finite_toSet.subset fun k hk => ?_
  by_contra hnc; apply hk; rw [← hc, Finsupp.sum, Finset.sum_apply, Finset.sum_eq_zero]
  intro i hi; change (c i * e i) k = 0
  have hne : k ≠ i := fun h => hnc (by rw [h]; exact hi)
  rw [Pi.mul_apply, e, Pi.single_eq_of_ne hne, mul_zero]

lemma sum_sn_eq (m : M) (S : Finset ℕ) (hS : (mem_M_finite m).toFinset ⊆ S) :
    (∑ n ∈ (mem_M_finite m).toFinset, sn n) = ∑ n ∈ S, if m.1 n = 0 then 0 else sn n := by
  calc (∑ n ∈ (mem_M_finite m).toFinset, sn n)
      = ∑ n ∈ (mem_M_finite m).toFinset, if m.1 n = 0 then 0 else sn n :=
        Finset.sum_congr rfl fun n hn => by simp [show m.1 n ≠ 0 from by simpa using hn]
    _ = ∑ n ∈ S, if m.1 n = 0 then 0 else sn n :=
        Finset.sum_subset hS fun n _ hnt => by simp [show m.1 n = 0 by by_contra h; exact hnt (by simpa using h)]

noncomputable def phiHom : ModuleCat.of RCat M ⟶ (moduleSpecΓFunctor (R := RCat)).obj F :=
  ModuleCat.ofHom (X := ModuleCat.of RCat M) (Y := (moduleSpecΓFunctor (R := RCat)).obj F)
    { toFun := fun m => (∑ n ∈ (mem_M_finite m).toFinset, sn n : Γ(F, (⊤ : (Spec RCat).Opens)))
      map_add' := fun m₁ m₂ => by
        let S := (mem_M_finite m₁).toFinset ∪ (mem_M_finite m₂).toFinset ∪ (mem_M_finite (m₁ + m₂)).toFinset
        change (∑ n ∈ (mem_M_finite (m₁ + m₂)).toFinset, sn n : Γ(F, (⊤ : (Spec RCat).Opens))) =
          (∑ n ∈ (mem_M_finite m₁).toFinset, sn n) + (∑ n ∈ (mem_M_finite m₂).toFinset, sn n)
        rw [sum_sn_eq _ S Finset.subset_union_right,
            sum_sn_eq _ S (Finset.subset_union_left.trans Finset.subset_union_left),
            sum_sn_eq _ S (Finset.subset_union_right.trans Finset.subset_union_left), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        change (if m₁.1 n + m₂.1 n = 0 then 0 else sn n) = _
        have h2 := two_smul_F (sn n)
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        rcases zmod2_cases (m₁.1 n) with h1 | h1 <;> rcases zmod2_cases (m₂.1 n) with h2' | h2' <;> simp [h1, h2', h2, h11]
      map_smul' := fun r m => by
        let S := (mem_M_finite m).toFinset ∪ (mem_M_finite (r • m)).toFinset
        change (∑ n ∈ (mem_M_finite (r • m)).toFinset, sn n : Γ(F, (⊤ : (Spec RCat).Opens))) =
          r • (∑ n ∈ (mem_M_finite m).toFinset, sn n : Γ(F, (⊤ : (Spec RCat).Opens)))
        rw [sum_sn_eq _ S Finset.subset_union_right, sum_sn_eq _ S Finset.subset_union_left, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        change (if r n * m.1 n = 0 then 0 else sn n) = r • (if m.1 n = 0 then 0 else sn n)
        rcases zmod2_cases (r n) with hr | hr <;> rcases zmod2_cases (m.1 n) with hm | hm <;> simp [hr, hm, r_smul_sn] }

lemma phiHom_e (n : ℕ) : phiHom.hom ⟨e n, Ideal.subset_span ⟨n, rfl⟩⟩ = sn n := by
  have hfin : (mem_M_finite ⟨e n, Ideal.subset_span ⟨n, rfl⟩⟩).toFinset = {n} := by
    ext k; simp only [Set.Finite.mem_toFinset, Function.mem_support, Finset.mem_singleton, e]
    by_cases h : k = n <;> simp [h]
  change (∑ k ∈ (mem_M_finite _).toFinset, sn k) = sn n; rw [hfin, Finset.sum_singleton]

noncomputable def phi : tilde (ModuleCat.of RCat M) ⟶ F :=
  ((tilde.adjunction (R := RCat)).homEquiv (ModuleCat.of RCat M) F).symm phiHom

lemma loc_stalk_eq_zero_or_one (x : PrimeSpectrum R) (n : ℕ) (hx : x ∈ Dn n)
    (z : Localization.AtPrime x.asIdeal) : z = 0 ∨ z = 1 := by
  induction z using Localization.induction_on with | H p =>
    rcases p with ⟨a, ⟨s, hs⟩⟩
    have hne : s * e n ∉ x.asIdeal := x.asIdeal.primeCompl.mul_mem hs hx
    have hsn : s n = 1 := by
      have hne0 : s * e n ≠ 0 := fun h0 => hne (by rw [h0]; exact x.asIdeal.zero_mem)
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hne0
      by_cases hkn : k = n
      · subst hkn; rcases zmod2_cases (s k) with hs0 | hs1
        · exact False.elim (hk (by simp [e, hs0]))
        · exact hs1
      · exact False.elim (hk (by simp [e, hkn]))
    have hed : e n * a = e n * (a n • (1 : R) * s) := by
      ext k; by_cases hkn : k = n
      · subst hkn; rcases zmod2_cases (a k) with ha0 | ha1
        · simp [e, ha0]
        · simp [e, hsn, ha1]
      · simp [e, hkn]
    have hloc : Localization.mk a ⟨s, hs⟩ = algebraMap R _ (a n • (1 : R)) := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
      exact (IsLocalization.eq_iff_exists x.asIdeal.primeCompl _).mpr ⟨⟨e n, hx⟩, hed⟩
    rcases zmod2_cases (a n) with ha0 | ha1
    · left; simpa [ha0] using hloc
    · right; simpa [ha1] using hloc

lemma Psh_map_u0 {n : ℕ} {U : Opens X} (hUD : U ≤ Dn n) :
    ((PresheafOfModules.presheaf P).map (homOfLE hUD).op (u0 n) :
      E.obj.obj (.op U) →₀ X.presheaf.obj (.op U)) =
      Finsupp.single (⟨hUD.trans (Dn_le_V n)⟩ : E.obj.obj (.op U)) (1 : X.presheaf.obj (.op U)) := by
  let R1 := X.ringCatSheaf.obj.obj (.op (Dn n))
  let R2 := X.ringCatSheaf.obj.obj (.op U)
  let fR : R1 →+* R2 := (X.ringCatSheaf.obj.map (homOfLE hUD).op).hom
  change (Finsupp.single (⟨Dn_le_V n⟩ : E.obj.obj (.op (Dn n))) (1 : R1)).sum
    (fun (y : E.obj.obj (.op (Dn n))) (r : R1) =>
      (fR r) • Finsupp.single (⟨hUD.trans y.down⟩ : E.obj.obj (.op U)) (1 : R2)) = _
  exact (Finsupp.sum_single_index (by simp)).trans (by rw [map_one, one_smul]; rfl)

lemma stalk_P_cases (x : X) (n : ℕ) (hxn : e n ∉ (x : PrimeSpectrum R).asIdeal) :
    (∀ w : ↥(TopCat.Presheaf.stalk (PresheafOfModules.presheaf P : TopCat.Presheaf AddCommGrpCat X) x),
      w = 0 ∨ w = TopCat.Presheaf.germ (PresheafOfModules.presheaf P : TopCat.Presheaf AddCommGrpCat X) (Dn n) x hxn (u0 n)) ∧
    TopCat.Presheaf.germ (PresheafOfModules.presheaf P : TopCat.Presheaf AddCommGrpCat X) (Dn n) x hxn (u0 n) ≠ 0 := by
  let Psh : TopCat.Presheaf AddCommGrpCat X := P.presheaf
  let x' : PrimeSpectrum.Top R := x
  have : x'.asIdeal.IsPrime := PrimeSpectrum.isPrime x'
  have hxDn : x ∈ Dn n := hxn
  refine ⟨fun w => ?_, fun hz => ?_⟩
  · obtain ⟨U, hUD, hxU, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq Psh w hxDn
    have hUV : (U : Opens (PrimeSpectrum R)) ≤ V := hUD.trans (Dn_le_V n); let w0 : E.obj.obj (.op U) := ⟨hUV⟩
    let s' : E.obj.obj (.op U) →₀ X.presheaf.obj (.op U) := s
    let t' : E.obj.obj (.op U) →₀ X.presheaf.obj (.op U) := Psh.map (homOfLE hUD).op (u0 n)
    have ht' : t' = Finsupp.single w0 (1 : X.presheaf.obj (.op U)) := Psh_map_u0 hUD
    have hs_eq : s' = (s' w0) • t' := by
      rw [ht']; ext ⟨h⟩
      change s' w0 = s' w0 * (Finsupp.single w0 (1 : X.presheaf.obj (.op U))) w0
      simp
    have hc : X.presheaf.germ U x hxU (s' w0) = 0 ∨ X.presheaf.germ U x hxU (s' w0) = X.presheaf.germ U x hxU 1 := by
      let isoX := (StructureSheaf.stalkIso R x').toRingEquiv.symm
      rcases loc_stalk_eq_zero_or_one x' n hxn (isoX (X.presheaf.germ U x hxU (s' w0))) with h0 | h1'
      · left; exact isoX.injective (h0.trans isoX.map_zero.symm)
      · right; exact isoX.injective (h1'.trans ((congr_arg isoX (map_one _)).trans isoX.map_one).symm)
    rcases hc with h0 | h1'
    · obtain ⟨W, hxW, iWU, _, hi0⟩ := X.presheaf.germ_eq x hxU hxU (s' w0) 0 (by simpa using h0)
      left; rw [← Psh.germ_res_apply iWU x hxW s]
      let tW : P.obj (.op W) := Psh.map iWU.op t'
      have hsmul : (Psh.map iWU.op s : P.obj (.op W)) =
          (X.ringCatSheaf.obj.map iWU.op (s' w0)) • tW := by
        change (P.map iWU.op).hom s' = _
        conv_lhs => rw [hs_eq]
        exact P.map_smul iWU.op (s' w0) t'
      have hi0' : X.ringCatSheaf.obj.map iWU.op (s' w0) = 0 := by
        change X.presheaf.map iWU.op (s' w0) = 0; simpa using hi0
      have h0W : Psh.map iWU.op s = 0 := by
        rw [hsmul, hi0']; exact zero_smul _ _
      rw [h0W, map_zero]
    · obtain ⟨W, hxW, iWU, iWU', hi1⟩ := X.presheaf.germ_eq x hxU hxU (s' w0) 1 h1'
      right; rw [← Psh.germ_res_apply iWU x hxW s]
      let tW : P.obj (.op W) := Psh.map iWU.op t'
      have hsmul : (Psh.map iWU.op s : P.obj (.op W)) =
          (X.ringCatSheaf.obj.map iWU.op (s' w0)) • tW := by
        change (P.map iWU.op).hom s' = _
        conv_lhs => rw [hs_eq]
        exact P.map_smul iWU.op (s' w0) t'
      have hi1' : X.ringCatSheaf.obj.map iWU.op (s' w0) = 1 := by
        change X.presheaf.map iWU.op (s' w0) = 1; simpa using hi1
      have h1W : Psh.map iWU.op s = Psh.map iWU.op (Psh.map (homOfLE hUD).op (u0 n)) := by
        change (Psh.map iWU.op s : P.obj (.op W)) = tW; rw [hsmul, hi1']; exact one_smul _ _
      rw [h1W, Psh.germ_res_apply iWU x hxW (Psh.map (homOfLE hUD).op (u0 n)),
        Psh.germ_res_apply (homOfLE hUD) x hxU (u0 n)]
  · obtain ⟨W, hxW, iWD, _, hi0⟩ := Psh.germ_eq x hxDn hxDn (u0 n) 0 (hz.trans (map_zero _).symm)
    have hsingle : Finsupp.single (⟨iWD.le.trans (Dn_le_V n)⟩ : E.obj.obj (.op W)) (1 : X.presheaf.obj (.op W)) = 0 := by
      have hi0' : ((PresheafOfModules.presheaf P).map (homOfLE iWD.le).op (u0 n) :
          E.obj.obj (.op W) →₀ X.presheaf.obj (.op W)) = 0 := by
        have h : Psh.map iWD.op (u0 n) = 0 := by simpa using hi0
        exact h
      rwa [Psh_map_u0 iWD.le] at hi0'
    have h10 : (1 : X.presheaf.obj (.op W)) = 0 := by
      simpa using DFunLike.congr_fun hsingle ⟨iWD.le.trans (Dn_le_V n)⟩
    let isoX := (StructureSheaf.stalkIso R x').toRingEquiv.symm
    have h10' := congr_arg isoX (congr_arg (X.presheaf.germ W x hxW) h10)
    exact one_ne_zero (isoX.map_one.symm.trans
      ((congr_arg isoX (map_one _)).symm.trans (h10'.trans ((congr_arg isoX (map_zero _)).trans isoX.map_zero))))

lemma stalk_bijective_of_mem_V (x : X) (hxV : (x : PrimeSpectrum R) ∈ V) :
    Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map phi).hom) := by
  let Psh : TopCat.Presheaf AddCommGrpCat X := P.presheaf
  let x' : PrimeSpectrum.Top R := x
  have : x'.asIdeal.IsPrime := PrimeSpectrum.isPrime x'
  have hlocMod : IsLocalizedModule x'.asIdeal.primeCompl (StructureSheaf.toStalkₗ R M x') := inferInstance
  have hxV' : ∃ n : ℕ, e n ∉ x'.asIdeal := (@mem_V_iff x').mp hxV
  obtain ⟨n, hxn⟩ := hxV'; have hxDn : x ∈ Dn n := hxn
  let MMod := ModuleCat.of RCat M
  let fStalk : M →ₗ[R] ↥(TopCat.Presheaf.stalk (moduleStructurePresheaf R M).presheaf x') :=
    StructureSheaf.toStalkₗ R M x'
  let gM : ↥(TopCat.Presheaf.stalk (moduleStructurePresheaf R M).presheaf x') :=
    fStalk ⟨e n, Ideal.subset_span ⟨n, rfl⟩⟩
  have hM_cases : ∀ z : ↥(TopCat.Presheaf.stalk (moduleStructurePresheaf R M).presheaf x'), z = 0 ∨ z = gM := fun z => by
    obtain ⟨⟨m, ⟨s, hs⟩⟩, hsz⟩ := IsLocalizedModule.surj x'.asIdeal.primeCompl fStalk z
    change s • z = fStalk m at hsz
    have hsx : s * e n ∈ x'.asIdeal.primeCompl := x'.asIdeal.primeCompl.mul_mem hs hxn
    have hsn : s n = 1 := by
      have hne0 : s * e n ≠ 0 := fun h0 => hsx (by rw [h0]; exact x'.asIdeal.zero_mem)
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hne0
      by_cases hkn : k = n
      · subst hkn; rcases zmod2_cases (s k) with hs0 | hs1
        · exact False.elim (hk (by simp [e, hs0]))
        · exact hs1
      · exact False.elim (hk (by simp [e, hkn]))
    have hmul : (s * e n) • z = (s * e n) • (if m.1 n = 0 then 0 else gM) := by
      have h1 : (s * e n) • z =
          fStalk ⟨e n * m.1, Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨n, rfl⟩)⟩ := by
        rw [mul_comm, mul_smul, hsz, ← map_smul]; rfl
      have h2 : (s * e n) • gM = gM := by
        rw [← map_smul]; congr 1; ext k; by_cases hkn : k = n <;> simp [e, hkn, hsn]
      rw [h1]; split_ifs with hm0
      · rw [smul_zero]; convert fStalk.map_zero using 2; ext k; by_cases hkn : k = n <;> simp [e, hkn, hm0]
      · rw [h2]; congr 2; ext k; by_cases hkn : k = n
        · subst hkn; rcases zmod2_cases (m.1 k) with hm0' | hm1 <;> simp_all [e]
        · simp [e, hkn]
    have hinj : z = if m.1 n = 0 then 0 else gM :=
      ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units fStalk ⟨s * e n, hsx⟩)).1 hmul
    by_cases hm0 : m.1 n = 0
    · left; simpa [hm0] using hinj
    · right; simpa [hm0] using hinj
  obtain ⟨hP_cases, hu0_ne⟩ := stalk_P_cases x n hxn
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat Psh
  let isoSh := asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology ↑X) Psh))
  let eSh := isoSh.addCommGroupIsoToAddEquiv
  let gF : ↥(TopCat.Presheaf.stalk F.presheaf x) := F.presheaf.Γgerm x (sn n)
  have hgF_eq : gF = eSh (Psh.germ (Dn n) x hxDn (u0 n)) := by
    dsimp only [gF, eSh, isoSh]
    rw [← F.presheaf.map_germ_eq_Γgerm (U := Dn n) (i := homOfLE le_top) x hxDn]
    change F.presheaf.germ (Dn n) x hxDn (F.presheaf.map (homOfLE le_top).op (sn n)) = _
    rw [sn, (snData n).2.1]
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (Dn n) x hxDn
      (CategoryTheory.toSheafify (Opens.grothendieckTopology ↑X) Psh) (u0 n)).symm
  have hF_cases : ∀ w : ↥(TopCat.Presheaf.stalk F.presheaf x), w = 0 ∨ w = gF := fun w => by
    rcases hP_cases (eSh.symm w) with h0 | h1
    · left; exact (eSh.apply_symm_apply w).symm.trans ((congr_arg eSh h0).trans (map_zero eSh))
    · right; exact (eSh.apply_symm_apply w).symm.trans ((congr_arg eSh h1).trans hgF_eq.symm)
  have hgF_ne : gF ≠ 0 := by
    rw [hgF_eq]; intro h0
    exact hu0_ne ((eSh.symm_apply_apply _).symm.trans ((congr_arg eSh.symm h0).trans (map_zero eSh.symm)))
  let phiStalk := (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map phi).hom
  have hmap_0 : phiStalk 0 = 0 := map_zero phiStalk.hom
  have hmap_gM : phiStalk gM = gF := by
    let Fsh : TopCat.Presheaf AddCommGrpCat X := ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj
    let Msh : TopCat.Presheaf AddCommGrpCat X := ((SheafOfModules.toSheaf X.ringCatSheaf).obj (tilde MMod)).obj
    let sM : Msh.obj (.op ⊤) := (tilde.toOpen MMod ⊤).hom ⟨e n, Ideal.subset_span ⟨n, rfl⟩⟩
    have hgM : gM = Msh.germ ⊤ x trivial sM := rfl
    have hstep : phiStalk (Msh.germ ⊤ x trivial sM) =
        Fsh.germ ⊤ x trivial (((SheafOfModules.toSheaf X.ringCatSheaf).map phi).hom.app (.op ⊤) sM) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply (U := ⊤) (x := x) trivial
        ((SheafOfModules.toSheaf X.ringCatSheaf).map phi).hom sM
    have hphi : (tilde.adjunction (R := RCat)).unit.app MMod ≫ moduleSpecΓFunctor.map phi = phiHom :=
      ((tilde.adjunction (R := RCat)).homEquiv_unit MMod F phi).symm.trans
        (((tilde.adjunction (R := RCat)).homEquiv MMod F).apply_symm_apply phiHom)
    have happ : (((SheafOfModules.toSheaf X.ringCatSheaf).map phi).hom.app (.op ⊤)) sM = sn n := by
      have h := congr_arg (fun f : MMod ⟶ (moduleSpecΓFunctor (R := RCat)).obj F =>
        f.hom ⟨e n, Ideal.subset_span ⟨n, rfl⟩⟩) hphi
      exact h.trans (phiHom_e n)
    have hgF' : Fsh.germ ⊤ x trivial (sn n) = gF := rfl
    exact (congr_arg phiStalk hgM).trans (hstep.trans ((congr_arg (Fsh.germ ⊤ x trivial) happ).trans hgF'))
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · rcases hM_cases a with rfl | rfl <;> rcases hM_cases b with rfl | rfl
    · rfl
    · exact absurd (hmap_0.symm.trans (hab.trans hmap_gM)) hgF_ne.symm
    · exact absurd (hmap_gM.symm.trans (hab.trans hmap_0)) hgF_ne
    · rfl
  · rcases hF_cases b with rfl | rfl
    · exact ⟨0, hmap_0⟩
    · exact ⟨gM, hmap_gM⟩

lemma stalk_bijective_of_not_mem_V (x : X) (hxV : (x : PrimeSpectrum R) ∉ V) :
    Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map phi).hom) := by
  let Psh : TopCat.Presheaf AddCommGrpCat X := P.presheaf
  let x' : PrimeSpectrum.Top R := x
  have : x'.asIdeal.IsPrime := PrimeSpectrum.isPrime x'
  have hlocMod : IsLocalizedModule x'.asIdeal.primeCompl (StructureSheaf.toStalkₗ R M x') := inferInstance
  have : Subsingleton ↥(TopCat.Presheaf.stalk (moduleStructurePresheaf R M).presheaf x') := ⟨fun a b => by
    let fStalk : M →ₗ[R] ↥(TopCat.Presheaf.stalk (moduleStructurePresheaf R M).presheaf x') :=
      StructureSheaf.toStalkₗ R M x'
    have hz : ∀ z : ↥(TopCat.Presheaf.stalk (moduleStructurePresheaf R M).presheaf x'), z = 0 := fun z => by
      obtain ⟨⟨m, ⟨s, hs⟩⟩, hsz⟩ := IsLocalizedModule.surj x'.asIdeal.primeCompl fStalk z
      change s • z = fStalk m at hsz
      have hm : m.1 ∈ Ideal.span (Set.range e) := m.2
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm; obtain ⟨c, hc⟩ := hm
      let S := c.support; let t : R := 1 - ∑ k ∈ S, e k
      have ht : t ∈ x'.asIdeal.primeCompl := fun htx => (PrimeSpectrum.isPrime x').ne_top <|
        (Ideal.eq_top_iff_one x'.asIdeal).mpr <| by
          have hsum : ∑ k ∈ S, e k ∈ x'.asIdeal := Ideal.sum_mem _ fun k _ => by
            by_contra hnk; exact hxV ((@mem_V_iff x').mpr ⟨k, hnk⟩)
          simpa [t] using Ideal.add_mem _ htx hsum
      have htm : t • m = 0 := Subtype.ext (by
        change t * m.1 = 0
        rw [← hc, Finsupp.sum, Finset.mul_sum, Finset.sum_eq_zero]
        intro i hi
        have hti : t * e i = 0 := by
          ext j; by_cases hij : j = i
          · subst hij; simp [t, e, Finset.sum_apply, S, hi]
          · simp [e, hij]
        change t * (c i * e i) = 0; rw [mul_left_comm, hti, mul_zero])
      have h0 : (t * s) • z = (t * s) • (0 : ↥(TopCat.Presheaf.stalk (moduleStructurePresheaf R M).presheaf x')) := by
        rw [smul_zero, mul_smul, hsz, ← map_smul, htm, map_zero]
      exact ((Module.End.isUnit_iff _).mp
        (IsLocalizedModule.map_units fStalk ⟨t * s, x'.asIdeal.primeCompl.mul_mem ht hs⟩)).1 h0
    rw [hz a, hz b]⟩
  have : Subsingleton ↥(TopCat.Presheaf.stalk Psh x) := ⟨fun a b => by
    have hz : ∀ z : ↥(TopCat.Presheaf.stalk Psh x), z = 0 := fun z => by
      obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Psh z
      have hU : ¬ (U : Opens (PrimeSpectrum R)) ≤ V := fun h => hxV (h hxU)
      have : Subsingleton (Psh.obj (.op U)) := by
        change Subsingleton (E.obj.obj (.op U) →₀ _); have : IsEmpty (E.obj.obj (.op U)) := ⟨fun p => hU p.down⟩; infer_instance
      rw [Subsingleton.elim s 0, map_zero]
    rw [hz a, hz b]⟩
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat Psh
  let isoSh := asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology ↑X) Psh))
  have hsubP : Subsingleton ↥((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).obj Psh) :=
    ‹Subsingleton ↥(TopCat.Presheaf.stalk Psh x)›
  have hsubF : Subsingleton ↥((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj) :=
    @Equiv.subsingleton _ _ isoSh.addCommGroupIsoToAddEquiv.toEquiv.symm hsubP
  have hsubM : Subsingleton ↥((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj (tilde (ModuleCat.of RCat M))).obj) :=
    ‹Subsingleton ↥(TopCat.Presheaf.stalk (moduleStructurePresheaf R M).presheaf x')›
  exact ⟨fun a b _ => hsubM.elim a b, fun b => ⟨0, hsubF.elim _ b⟩⟩

lemma isIso_phi : IsIso phi := by
  have hstalk : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map phi).hom) := fun x => by
    rw [ConcreteCategory.isIso_iff_bijective]
    by_cases hxV : (x : PrimeSpectrum R) ∈ V
    · exact stalk_bijective_of_mem_V x hxV
    · exact stalk_bijective_of_not_mem_V x hxV
  have hsh : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map phi) :=
    TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ((SheafOfModules.toSheaf X.ringCatSheaf).map phi)
  have hpres : IsIso ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map phi.val) :=
    Functor.map_isIso (sheafToPresheaf (Opens.grothendieckTopology ↑X) AddCommGrpCat)
      ((SheafOfModules.toSheaf X.ringCatSheaf).map phi)
  have hfg : IsIso phi.val :=
    isIso_of_reflects_iso phi.val (PresheafOfModules.toPresheaf X.ringCatSheaf.obj)
  exact ⟨⟨inv phi.val⟩, SheafOfModules.hom_ext (IsIso.hom_inv_id phi.val),
    SheafOfModules.hom_ext (IsIso.inv_hom_id phi.val)⟩

lemma F_isQuasicoherent : F.IsQuasicoherent := by
  change SheafOfModules.isQuasicoherent (Spec RCat).ringCatSheaf F
  rw [← AlgebraicGeometry.essImage_tilde (R := RCat)]
  exact ⟨ModuleCat.of RCat M, ⟨@asIso _ _ _ _ phi isIso_phi⟩⟩

end OMA.P_mo_263722

open OMA.S_mo_263722 OMA.P_mo_263722

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263722.main) := fun h => not_locallyConstant (h X E F_isQuasicoherent)
