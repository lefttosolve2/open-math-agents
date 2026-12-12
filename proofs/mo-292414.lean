import OMAStatements.S_mo_292414

open AlgebraicGeometry TopologicalSpace CategoryTheory OMA.S_mo_292414
noncomputable section
namespace PrincipalCriteria
variable {X : Scheme} [IsIntegral X] {U V : X.Opens}

lemma gp (U : X.Opens) [h : Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)

lemma meet (U V : X.Opens) [Nonempty U] [Nonempty V] : Nonempty ↥(U ⊓ V : X.Opens) :=
  ⟨genericPoint X, gp U, gp V⟩

lemma res [Nonempty U] [Nonempty V] (i : U ⟶ V) (f : Γ(X, V)) :
    X.germToFunctionField U (X.presheaf.map i.op f) = X.germToFunctionField V f :=
  X.presheaf.germ_res_apply i (genericPoint X) (gp U) f

lemma restrictReg {a : X.functionField} (h : RegularOn X V a) (i : U ≤ V) :
    RegularOn X U a := by
  intro hU
  have hV : Nonempty V := ⟨_, i (gp U)⟩
  obtain ⟨s, hs⟩ := h hV
  exact ⟨X.presheaf.map (homOfLE i).op s, (res _ s).trans hs⟩

lemma glue {a : X.functionField}
    (h : ∀ x : U, ∃ V : X.Opens, x.val ∈ V ∧ V ≤ U ∧ RegularOn X V a) :
    RegularOn X U a := by
  intro hU
  choose W hw sub reg using h
  have ne (i : U) : Nonempty (W i) := ⟨_, hw i⟩
  choose s hs using fun i => reg i (ne i)
  have compat : X.presheaf.IsCompatible W s := by
    intro i j
    have hne : Nonempty ↥(W i ⊓ W j : X.Opens) := meet (W i) (W j)
    apply @Scheme.germToFunctionField_injective X _ _ hne
    exact (@res X _ _ _ hne (ne i) _ _).trans ((hs i).trans ((hs j).symm.trans (@res X _ _ _ hne (ne j) _ _).symm))
  have cov : U ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩, hw _⟩
  obtain ⟨f,hf,_⟩ := X.sheaf.existsUnique_gluing' W U (fun i => homOfLE (sub i)) cov s compat
  let i := Classical.choice hU
  exact ⟨f, (@res X _ _ _ (ne i) hU (homOfLE (sub i)) f).symm.trans
    ((congrArg (valAt X (W i) (ne i)) (hf i)).trans (hs i))⟩

lemma nz [Nonempty U] (f : Γ(X, U)) :
    Nonempty (X.basicOpen f) ↔ X.germToFunctionField U f ≠ 0 := by
  constructor
  · intro h
    exact isUnit_iff_ne_zero.mp ((X.mem_basicOpen f _ (gp U)).mp (gp _))
  · intro h
    exact ⟨_, (X.mem_basicOpen f _ (gp U)).mpr (isUnit_iff_ne_zero.mpr h)⟩

lemma bridge (L : Line X) (n : ℤ) (s : ∀ i, Γ(X, L.U i)) (j : X) :
    Glues L n s ↔ ∃ a : X.functionField, ∀ i, coeff L s i = L.g i j ^ n * a := by
  constructor
  · exact fun h => ⟨_, fun i => h i j⟩
  · rintro ⟨a, ha⟩ i k
    rw [ha i, ha k, ← mul_assoc, ← mul_zpow, L.cocycle]

lemma pointwise : Ample (unitLine X) ↔ Separates X := by
  constructor
  · intro h V x hx
    obtain ⟨n,_,s,_,W,_,hw,le,eq⟩ := h V x hx
    have e : W ⊓ ⊤ = X.basicOpen (s x) := eq x
    rw [inf_top_eq] at e
    exact ⟨s x, e ▸ hw, e ▸ le⟩
  · intro h V x hx
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
    obtain ⟨f,hf,le⟩ := h A x hxA
    have aff : IsAffineOpen (X.basicOpen f) := by
      have H := hA.basicOpen (X.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op f)
      rwa [X.basicOpen_res, inf_eq_right.mpr le] at H
    refine ⟨1, by decide, fun _ => f, ?_, X.basicOpen f, aff, hf, le.trans hAV, ?_⟩
    · intro i j
      simp [coeff, unitLine]
    · intro i
      exact inf_top_eq _

lemma neG (L : Line X) (i j : X) : L.g i j ≠ 0 := by
  intro h
  have e := L.cocycle i j i
  rw [h, zero_mul, L.diag] at e
  exact zero_ne_one e

local instance topNE (Y : Scheme) [IsIntegral Y] : Nonempty (⊤ : Y.Opens) :=
  ⟨genericPoint Y, trivial⟩

lemma dualToSmall (L : Line X) (ha : Ample L) (hd : HasDual L) : SmallOpens X := by
  obtain ⟨t,ht,j,hj⟩ := hd
  intro V hv
  obtain ⟨n,hn,s,hs,W,_,hw,le,eq⟩ := ha V _ (gp V)
  have ne (i : X) : Nonempty (L.U i) := ⟨i,L.mem i⟩
  let a := coeff L s j * coeff L t j ^ n
  let p := fun i => s i * t i ^ n
  have hp (i : X) : valAt X (L.U i) (ne i) (p i) = a := by
    unfold p valAt
    rw [map_mul (X.germToFunctionField (L.U i)).hom, map_pow]
    change coeff L s i * coeff L t i ^ n = a
    rw [hs i j, ht i j, zpow_natCast, zpow_neg_one, mul_pow, inv_pow]
    unfold a
    have h := pow_ne_zero n (neG L i j)
    field_simp
  have reg : RegularOn X ⊤ a := by
    apply glue
    intro x
    exact ⟨L.U x.val, L.mem _, le_top, fun _ => ⟨p _, hp _⟩⟩
  obtain ⟨f,hf⟩ := reg inferInstance
  refine ⟨f, (nz f).mpr ?_, ?_⟩
  · change valAt X ⊤ (topNE X) f ≠ 0
    rw [hf]
    have ns : Nonempty (X.basicOpen (s j)) := by
      rw [← eq j]
      exact ⟨_, hw, gp (L.U j)⟩
    refine mul_ne_zero ((nz (s j)).mp ns) (pow_ne_zero n ?_)
    intro h
    apply hj
    apply X.germToFunctionField_injective (L.U j)
    exact h.trans (map_zero (X.germToFunctionField (L.U j)).hom).symm
  · intro i hi
    let k := homOfLE (le_top : L.U i ≤ ⊤)
    have e : X.presheaf.map k.op f = p i :=
      X.germToFunctionField_injective _ ((res k f).trans (hf.trans (hp i).symm))
    have m : i ∈ X.basicOpen (X.presheaf.map k.op f) := by
      rw [X.basicOpen_res]
      exact ⟨L.mem _,hi⟩
    rw [e, show p i = s i * t i ^ n from rfl, X.basicOpen_mul, ← eq i] at m
    exact le m.1.1

lemma regMul {a b : X.functionField} (ha : RegularOn X U a) (hb : RegularOn X U b) :
    RegularOn X U (a * b) := by
  intro h
  obtain ⟨s,hs⟩ := ha h
  obtain ⟨t,ht⟩ := hb h
  exact ⟨s*t,(map_mul (X.germToFunctionField U).hom s t).trans (congrArg₂ (· * ·) hs ht)⟩

/-- Clear denominators on a single affine chart. -/
lemma clearChart [Nonempty U] (hu : IsAffineOpen U) (f : Γ(X, ⊤))
    (hf : Nonempty (X.basicOpen f)) (a : X.functionField)
    (ha : RegularOn X (U ⊓ X.basicOpen f) a) :
    ∃ n : ℕ, ∀ m ≥ n, RegularOn X U (a * X.germToFunctionField ⊤ f ^ m) := by
  let k := homOfLE (le_top : U ≤ ⊤)
  let b := X.presheaf.map k.op f
  have eq : X.basicOpen b = U ⊓ X.basicOpen f := X.basicOpen_res f k.op
  have nb : Nonempty (X.basicOpen b) := eq.symm ▸ meet U (X.basicOpen f)
  rw [← eq] at ha
  obtain ⟨z,hz⟩ := ha nb
  have loc := hu.isLocalization_basicOpen b
  obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj b z
  let r := homOfLE (X.basicOpen_le b)
  have e : a * X.germToFunctionField ⊤ f ^ n = X.germToFunctionField U c := by
    change z * (X.presheaf.map r.op b) ^ n = X.presheaf.map r.op c at hc
    have e := congrArg (X.germToFunctionField (X.basicOpen b)).hom hc
    rw [map_mul, map_pow] at e
    change X.germToFunctionField (X.basicOpen b) z *
      X.germToFunctionField (X.basicOpen b) (X.presheaf.map r.op b) ^ n =
      X.germToFunctionField (X.basicOpen b) (X.presheaf.map r.op c) at e
    rw [res r b, res r c, res k f] at e
    rw [← hz]
    exact e
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, ← mul_assoc, e]
  apply regMul
  · exact fun _ => ⟨c,rfl⟩
  · intro _
    exact ⟨b^d, (map_pow (X.germToFunctionField U).hom b d).trans
      (congrArg (· ^ d) (res k f))⟩

/-- A local dual frame over a global principal open extends after multiplication
by a common power. The finite subcover need not contain the chosen chart. -/
lemma extendDual [CompactSpace X] (L : Line X) (j : X) (f : Γ(X, ⊤))
    (hf : Nonempty (X.basicOpen f)) (sub : X.basicOpen f ≤ L.U j) :
    HasDual L := by
  classical
  have charts (i : X) : ∃ A : X.Opens, i ∈ A ∧ IsAffineOpen A ∧ A ≤ L.U i := by
    obtain ⟨_, ⟨A, hA, rfl⟩, hi, h⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (L.mem i) (L.U i).isOpen
    exact ⟨A,hi,hA,h⟩
  choose A mem aff inc using charts
  let b := X.germToFunctionField ⊤ f
  have localExt (i : X) : ∃ n : ℕ, ∀ m ≥ n, RegularOn X (A i) (L.g j i * b ^ m) := by
    have ne : Nonempty (A i) := ⟨i, mem i⟩
    apply clearChart (aff i) f hf
    exact restrictReg (L.reg j i) (le_inf (inf_le_right.trans sub) (inf_le_left.trans (inc i)))
  choose n hn using localExt
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (A i : Set X))
    (fun i => (A i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  let N := t.sup n
  have reg (i : X) : RegularOn X (L.U i) (L.g j i * b ^ N) := by
    apply glue
    intro x
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x.val))
    obtain ⟨hkt,hx⟩ := Set.mem_iUnion.mp hk
    refine ⟨A k ⊓ L.U i, ⟨hx,x.property⟩, inf_le_right, ?_⟩
    rw [← L.cocycle j k i, mul_right_comm]
    exact regMul (restrictReg (hn k N (Finset.le_sup hkt)) inf_le_left)
      (restrictReg (L.reg k i) (inf_le_inf (inc k) le_rfl))
  choose s hs using fun i => reg i ⟨i,L.mem i⟩
  refine ⟨s, (bridge L (-1) s j).mpr ⟨b ^ N, ?_⟩, j, ?_⟩
  · intro i
    have e : (L.g i j)⁻¹ = L.g j i := by
      apply inv_eq_of_mul_eq_one_right
      rw [L.cocycle, L.diag]
    rw [zpow_neg_one, e]
    exact hs i
  · intro h
    have ne : Nonempty (L.U j) := ⟨j,L.mem j⟩
    have e := hs j
    rw [h, L.diag, one_mul] at e
    exact pow_ne_zero N ((nz f).mp hf) (e.symm.trans (map_zero (X.germToFunctionField _).hom))

lemma allDual [CompactSpace X] (h : SmallOpens X) (L : Line X) : HasDual L := by
  let j := genericPoint X
  obtain ⟨f,hf,sub⟩ := h (L.U j) ⟨j,L.mem j⟩
  exact extendDual L j f hf sub

lemma obstruction : Obstruction X ↔ ¬ SmallOpens X := by
  have iff0 (f : Γ(X, ⊤)) : Nonempty (X.basicOpen f) ↔ f ≠ 0 := by
    rw [nz]
    have e := (X.germToFunctionField_injective ⊤).ne_iff (x := f) (y := 0)
    rwa [map_zero (X.germToFunctionField ⊤).hom] at e
  unfold Obstruction SmallOpens
  simp only [iff0]
  push Not
  exact exists_congr fun V => and_congr_right fun _ =>
    forall_congr' fun f => by tauto

lemma quasi [CompactSpace X] : Separates X ↔ X.IsQuasiAffine := by
  constructor
  · intro h
    apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
    intro x
    obtain ⟨_,_,s,_,W,aff,hw,_,eq⟩ :=
      pointwise.mpr h ⊤ x trivial
    have e : W ⊓ ⊤ = X.basicOpen (s x) := eq x
    rw [inf_top_eq] at e
    exact ⟨s x, e ▸ aff, e ▸ hw⟩
  · intro h V x hx
    obtain ⟨_,⟨_,⟨f,_,rfl⟩,rfl⟩,hx',sub⟩ :=
      (Scheme.IsQuasiAffine.isBasis_basicOpen X).exists_subset_of_mem_open hx V.isOpen
    exact ⟨f,hx',sub⟩

/-- Extend a function on a principal open up to a power of its denominator. -/
lemma extendFunction [CompactSpace X] (f : Γ(X, ⊤)) (hf : Nonempty (X.basicOpen f))
    (z : Γ(X, X.basicOpen f)) :
    ∃ (g : Γ(X, ⊤)) (n : ℕ),
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op g =
        z * X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n := by
  classical
  let a := X.germToFunctionField (X.basicOpen f) z
  let b := X.germToFunctionField ⊤ f
  have charts (i : X) : ∃ A : X.Opens, i ∈ A ∧ IsAffineOpen A := by
    obtain ⟨_, ⟨A, hA, rfl⟩, hi, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show i ∈ (⊤ : X.Opens) from trivial)
        (⊤ : X.Opens).isOpen
    exact ⟨A,hi,hA⟩
  choose A mem aff using charts
  have localExt (i : X) : ∃ n : ℕ, ∀ m ≥ n, RegularOn X (A i) (a * b ^ m) := by
    have ne : Nonempty (A i) := ⟨i, mem i⟩
    apply clearChart (aff i) f hf
    exact restrictReg (V := X.basicOpen f) (fun _ => ⟨z,rfl⟩) inf_le_right
  choose n hn using localExt
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (A i : Set X))
    (fun i => (A i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  let N := t.sup n
  have reg : RegularOn X ⊤ (a * b ^ N) := by
    apply glue
    intro x
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x.val))
    obtain ⟨hkt,hx⟩ := Set.mem_iUnion.mp hk
    exact ⟨A k,hx,le_top,hn k N (Finset.le_sup hkt)⟩
  obtain ⟨g,hg⟩ := reg (topNE X)
  refine ⟨g,N,?_⟩
  apply X.germToFunctionField_injective _
  rw [res, map_mul (X.germToFunctionField _).hom, map_pow]
  exact hg.trans (congrArg (fun u => a * u ^ N) (res (homOfLE (X.basicOpen_le f)) f).symm)

lemma principal [CompactSpace X] : SmallOpens X ↔
    ∃ f : Γ(X, ⊤), Nonempty (X.basicOpen f) ∧ IsAffineOpen (X.basicOpen f) := by
  constructor
  · intro h
    obtain ⟨_, ⟨A,hA,rfl⟩,hx,_⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show genericPoint X ∈ (⊤ : X.Opens) from trivial) (⊤ : X.Opens).isOpen
    obtain ⟨f,hf,sub⟩ := h A ⟨_,hx⟩
    refine ⟨f,hf,?_⟩
    have H := hA.basicOpen (X.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op f)
    rwa [X.basicOpen_res, inf_eq_right.mpr sub] at H
  · rintro ⟨f,hf,aff⟩ V hv
    obtain ⟨z,hz,hm⟩ := aff.exists_basicOpen_le (⟨_,gp V⟩ : V) (gp _)
    obtain ⟨g,n,e⟩ := extendFunction f hf z
    refine ⟨f * g,?_,?_⟩
    · rw [X.basicOpen_mul, ← X.basicOpen_res g (homOfLE (X.basicOpen_le f)).op, e]
      apply (nz _).mpr
      rw [map_mul (X.germToFunctionField _).hom, map_pow]
      exact mul_ne_zero ((nz z).mp ⟨_,hm⟩)
        (pow_ne_zero _ ((res (homOfLE (X.basicOpen_le f)) f).symm ▸ (nz f).mp hf))
    · rw [X.basicOpen_mul, ← X.basicOpen_res g (homOfLE (X.basicOpen_le f)).op, e,
        X.basicOpen_mul]
      exact inf_le_left.trans hz

lemma mapTest (L : Line X) (s : ∀ i, Γ(X, L.U i)) :
    Glues L (-1) s ↔ ∀ (i j : X) (h : Nonempty ↥(L.U i ⊓ L.U j : X.Opens))
    (u : Γ(X, L.U i ⊓ L.U j)), valAt X _ h u = L.g i j →
      X.presheaf.map ((L.U i).infLELeft (L.U j)).op (s i) * u =
      X.presheaf.map ((L.U i).infLERight (L.U j)).op (s j) := by
  have ne (i : X) : Nonempty (L.U i) := ⟨i,L.mem i⟩
  have test (i j : X) (h : Nonempty ↥(L.U i ⊓ L.U j : X.Opens))
      (u : Γ(X, L.U i ⊓ L.U j)) (hu : valAt X _ h u = L.g i j) :
      (X.presheaf.map ((L.U i).infLELeft (L.U j)).op (s i) * u =
        X.presheaf.map ((L.U i).infLERight (L.U j)).op (s j)) ↔
        coeff L s i = L.g i j ^ (-1 : ℤ) * coeff L s j := by
    rw [← (@Scheme.germToFunctionField_injective X _ _ h).eq_iff,
      map_mul (@Scheme.germToFunctionField X _ _ h).hom]
    change valAt X _ h (X.presheaf.map ((L.U i).infLELeft (L.U j)).op (s i)) *
      valAt X _ h u = valAt X _ h (X.presheaf.map ((L.U i).infLERight (L.U j)).op (s j)) ↔ _
    rw [hu, zpow_neg_one]
    unfold valAt
    rw [@res X _ _ _ h (ne i) ((L.U i).infLELeft (L.U j)) (s i),
      @res X _ _ _ h (ne j) ((L.U i).infLERight (L.U j)) (s j)]
    change coeff L s i * L.g i j = coeff L s j ↔ _
    have hne := neG L i j
    field_simp
  constructor
  · exact fun hs i j h u hu => (test i j h u hu).mpr (hs i j)
  · intro hs i j
    have h := meet (L.U i) (L.U j)
    obtain ⟨u,hu⟩ := L.reg i j h
    exact (test i j h u hu).mp (hs i j h u hu)

lemma maps (L : Line X) : HasDual L ↔ Nontrivial (Multipliers L) := by
  classical
  let z : Multipliers L := ⟨fun _ => 0, by
    intro i j h u hu
    simp⟩
  constructor
  · rintro ⟨s,hs,i,hi⟩
    refine ⟨⟨⟨s,(mapTest L s).mp hs⟩,z,?_⟩⟩
    intro e
    exact hi (congrArg (fun t : Multipliers L => t.val i) e)
  · intro h
    obtain ⟨s,hs⟩ := exists_ne z
    refine ⟨s.val,(mapTest L _).mpr s.property,?_⟩
    by_contra! hall
    exact hs (Subtype.ext (funext hall))

end PrincipalCriteria

open PrincipalCriteria

theorem OMA.solution : type_of% @OMA.S_mo_292414.main := by
  intro X _ _ ample
  obtain ⟨M,hM⟩ := ample
  refine ⟨pointwise, ?_, ?_, ?_, allDual, quasi, principal, maps, bridge⟩
  · constructor
    · rintro ⟨L,hL,hd⟩
      exact dualToSmall L hL hd
    · exact fun h => ⟨M,hM,allDual h M⟩
  · rw [obstruction]
    constructor
    · rintro ⟨L,_,hd⟩ h
      exact hd (allDual h L)
    · exact fun h => ⟨M,hM,fun hd => h (dualToSmall M hM hd)⟩
  · rw [obstruction]
    exact ⟨fun h hs => h M hM (allDual hs M), fun h L ha hd => h (dualToSmall L ha hd)⟩
