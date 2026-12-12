import OMAStatements.S_mo_292414
import Mathlib

-- Problem: mo-292414
-- Upstream: https://mathoverflow.net/questions/292414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open AlgebraicGeometry CategoryTheory


namespace OMA.Aux_mo_292414
open OMA.S_mo_292414 TopologicalSpace
variable {X : Scheme} [IsIntegral X]

noncomputable abbrev v (U : X.Opens) [Nonempty U] := (X.germToFunctionField U).hom

lemma vr {U V : X.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U) (s : Γ(X,U)) :
    v V (X.presheaf.map i.op s) = v U s :=
  X.presheaf.germ_res_apply i _ _ s

lemma inter {U V : X.Opens} (h : Nonempty U) (k : Nonempty V) :
    Nonempty (U ⊓ V : X.Opens) :=
  ⟨⟨genericPoint X, ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h),
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using k)⟩⟩

lemma nz {U : X.Opens} [Nonempty U] (s : Γ(X,U)) :
    Nonempty (X.basicOpen s) ↔ v U s ≠ 0 := by
  refine Iff.trans (show Nonempty (X.basicOpen s) ↔ (X.basicOpen s : Set X).Nonempty from by simp) ?_
  rw [← not_iff_not, Opens.not_nonempty_iff_eq_bot, basicOpen_eq_bot_iff, not_not]
  exact ⟨fun e => e ▸ map_zero (v U), fun e =>
    X.germToFunctionField_injective U (e.trans (map_zero (v U)).symm)⟩

def R (U : X.Opens) [Nonempty U] (a : X.functionField) := ∃ s, v U s = a

lemma down {U V : X.Opens} [Nonempty U] [Nonempty V] {a : X.functionField}
    (h : R U a) (l : V ≤ U) : R V a := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨_, vr (homOfLE l) s⟩

lemma prod {U : X.Opens} [Nonempty U] {a b : X.functionField}
    (h : R U a) (k : R U b) : R U (a*b) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := k
  exact ⟨s*t,map_mul _ _ _⟩

lemma localR {U : X.Opens} [Nonempty U] {a : X.functionField}
    (h : ∀ x : U, ∃ V : X.Opens, ∃ hx : x.val ∈ V, V ≤ U ∧
      @R X _ V ⟨⟨_,hx⟩⟩ a) : R U a := by
  unfold R at *
  choose V hx l s hs using h
  have hv : ∀ i, Nonempty (V i) := fun i => ⟨⟨_,hx i⟩⟩
  obtain ⟨t,ht,-⟩ := X.sheaf.existsUnique_gluing' V U (fun i => homOfLE (l i))
    (fun x hx' => Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx _⟩) s (by
      intro i j
      have vi := hv i
      have vj := hv j
      have vij := inter vi vj
      apply X.germToFunctionField_injective _
      exact (vr _ (s i)).trans ((hs i).trans ((hs j).symm.trans (vr _ (s j)).symm)))
  let i := Classical.arbitrary U
  have vi := hv i
  exact ⟨t,(vr (homOfLE (l i)) t).symm.trans ((congrArg (v (V i)) (ht i)).trans (hs i))⟩


local instance topNe : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩

lemma clearA {U : X.Opens} [Nonempty U] (hu : IsAffineOpen U)
    (f : Γ(X,⊤)) (hf : Nonempty (X.basicOpen f)) (a : X.functionField)
    (ha : ∀ h : Nonempty (U ⊓ X.basicOpen f : X.Opens), @R X _ _ h a) :
    ∃ n : ℕ, R U (v ⊤ f ^ n * a) := by
  let i : U ⟶ ⊤ := homOfLE le_top
  let g := X.presheaf.map i.op f
  have eg : X.basicOpen g = U ⊓ X.basicOpen f := X.basicOpen_res f i.op
  have hg : Nonempty (X.basicOpen g) := eg.symm ▸ inter inferInstance hf
  have hr : R (X.basicOpen g) a := by
    revert hg
    rw [eg]
    exact ha
  obtain ⟨s,hs⟩ := hr
  obtain ⟨n,t,ht⟩ := exists_eq_pow_mul_of_isAffineOpen X U hu g s
  refine ⟨n,t,?_⟩
  let j : X.basicOpen g ⟶ U := homOfLE (X.basicOpen_le g)
  rw [← vr j t]
  change X.presheaf.map j.op t = (X.presheaf.map j.op g)^n * s at ht
  rw [ht,map_mul,map_pow,vr,hs,show v U g = v ⊤ f from vr i f]


lemma clearAll [CompactSpace X] (L : Line X) (f : Γ(X,⊤)) (hf : Nonempty (X.basicOpen f))
    (a : X → X.functionField) (ha : ∀ i j, a i = L.g j i * a j)
    (hr : ∀ i, RegularOn X (L.U i ⊓ X.basicOpen f) (a i)) :
    ∃ n : ℕ, ∀ i, RegularOn X (L.U i) (v ⊤ f ^ n * a i) := by
  classical
  have aux (i : X) : ∃ U : X.Opens, i ∈ U ∧ U ≤ L.U i ∧ IsAffineOpen U := by
    obtain ⟨_,⟨U,hU,rfl⟩,hi,l⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (L.mem i) (L.U i).isOpen
    exact ⟨U,hi,l,hU⟩
  choose U hu l aff using aux
  have ne (i : X) : Nonempty (U i) := ⟨⟨_,hu i⟩⟩
  have step (i : X) : ∃ n : ℕ, @R X _ (U i) (ne i) (v ⊤ f ^ n * a i) := by
    have := ne i
    apply clearA (aff i) f hf
    intro h
    have hi : Nonempty (L.U i) := ⟨⟨_,L.mem i⟩⟩
    have hij := inter hi hf
    exact down (hr i hij) (inf_le_inf (l i) le_rfl)
  choose n hn using step
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun i => (U i : Set X))
    (fun i => (U i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hu x⟩)
  refine ⟨s.sup n, fun i hi => ?_⟩
  apply localR
  intro x
  obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x.val))
  have h : x.val ∈ L.U i ⊓ U j := ⟨x.property,hx⟩
  refine ⟨_,h,inf_le_left,?_⟩
  have hw : Nonempty (L.U i ⊓ U j : X.Opens) := ⟨⟨_,h⟩⟩
  have uj := ne j
  have lj : Nonempty (L.U j) := ⟨⟨_,L.mem j⟩⟩
  have ji := inter lj hi
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup hj : n j ≤ s.sup n)
  rw [hm,ha i j, pow_add,show v ⊤ f ^ n j * v ⊤ f ^ m * (L.g j i * a j) =
    L.g j i * (v ⊤ f ^ m * (v ⊤ f ^ n j * a j)) by ring]
  apply prod (down (L.reg j i ji) (le_inf (inf_le_right.trans (l j)) inf_le_left))
  apply prod _ (down (hn j) inf_le_right)
  exact down (U := ⊤) ⟨f^m,map_pow _ _ _⟩ le_top


lemma invg (L : Line X) (i j : X) : L.g i j ^ (-1 : ℤ) = L.g j i := by
  rw [zpow_neg_one]
  exact (eq_inv_of_mul_eq_one_left ((L.cocycle j i j).trans (L.diag j))).symm

lemma dual [CompactSpace X] (h : SmallOpens X) (L : Line X) : HasDual L := by
  let j := genericPoint X
  have hj : Nonempty (L.U j) := ⟨⟨_,L.mem j⟩⟩
  obtain ⟨f,hf,l⟩ := h _ hj
  obtain ⟨n,hn⟩ := clearAll L f hf (L.g j) (fun i k => by rw [mul_comm,L.cocycle])
    (by
      intro i hi
      have ui : Nonempty (L.U i) := ⟨⟨_,L.mem i⟩⟩
      have ji := inter hj ui
      exact down (L.reg j i ji) (le_inf (inf_le_right.trans l) inf_le_left))
  choose s hs using fun i => hn i ⟨⟨_,L.mem i⟩⟩
  have e (i : X) : coeff L s i = v ⊤ f ^ n * L.g j i := hs i
  refine ⟨s,fun i k => ?_,j,?_⟩
  · rw [e,e,invg,mul_left_comm, mul_comm (L.g k i), L.cocycle]
  · have eq : v (L.U j) (s j) = v ⊤ f ^ n * L.g j j := e j
    rw [L.diag,mul_one] at eq
    intro hz
    rw [hz,map_zero] at eq
    exact pow_ne_zero n ((nz f).mp hf) eq.symm

lemma small (L : Line X) (h : Ample L) (d : HasDual L) : SmallOpens X := by
  obtain ⟨t,ht,j,hj⟩ := d
  intro V hv
  obtain ⟨⟨x,hx⟩⟩ := hv
  obtain ⟨n,_,s,hs,W,_,hw,l,he⟩ := h V x hx
  let a := fun i => coeff L s i * coeff L t i ^ n
  have eq (i k : X) : a i = a k := by
    unfold a
    rw [hs i k,ht i k,invg,zpow_natCast,mul_pow]
    calc
      _ = (L.g i k * L.g k i)^n * (coeff L s k * coeff L t k ^ n) := by
        rw [mul_pow]
        ring
      _ = _ := by rw [L.cocycle,L.diag,one_pow,one_mul]
  have r : R (⊤ : X.Opens) (a j) := by
    apply localR
    intro y
    refine ⟨_,L.mem y.val,le_top,?_⟩
    rw [← eq y.val j]
    have uy : Nonempty (L.U y.val) := ⟨⟨_,L.mem _⟩⟩
    exact ⟨s y.val * t y.val ^ n,by rw [map_mul,map_pow]; rfl⟩
  obtain ⟨f,hf⟩ := r
  have uj : Nonempty (L.U j) := ⟨⟨_,L.mem _⟩⟩
  have sw : Nonempty (X.basicOpen (s j)) := by
    rw [← he]
    exact inter ⟨⟨x,hw⟩⟩ uj
  refine ⟨f,(nz f).mpr ?_,fun y hy => ?_⟩
  · rw [hf]
    apply mul_ne_zero ((nz (s j)).mp sw)
    apply pow_ne_zero
    exact fun e => hj (X.germToFunctionField_injective _ (e.trans (map_zero (v _)).symm))
  · have uy : Nonempty (L.U y) := ⟨⟨_,L.mem _⟩⟩
    let i : L.U y ⟶ ⊤ := homOfLE le_top
    have e : X.presheaf.map i.op f = s y * t y ^ n := by
      apply X.germToFunctionField_injective _
      change v (L.U y) _ = v (L.U y) _
      rw [vr,hf,← eq y j,map_mul,map_pow]
      rfl
    have hy' : y ∈ X.basicOpen (X.presheaf.map i.op f) := by
      rw [X.basicOpen_res]
      exact ⟨L.mem _,hy⟩
    rw [e,X.basicOpen_mul,← he] at hy'
    exact l hy'.1.1


omit [IsIntegral X] in
lemma affSub {U : X.Opens} (hu : IsAffineOpen U) (f : Γ(X,⊤)) (l : X.basicOpen f ≤ U) :
    IsAffineOpen (X.basicOpen f) := by
  have h := hu.basicOpen (X.presheaf.map (homOfLE le_top).op f)
  rwa [X.basicOpen_res,inf_eq_right.mpr l] at h

omit [IsIntegral X] in
lemma affAt (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  exact ⟨U,hU,hx⟩

omit [IsIntegral X] in
lemma quasi [CompactSpace X] : Separates X ↔ X.IsQuasiAffine := by
  constructor
  · intro h
    apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
    intro x
    obtain ⟨U,hu,hx⟩ := affAt x
    obtain ⟨f,hf,l⟩ := h U x hx
    exact ⟨f,affSub hu f l,hf⟩
  · intro h V x hx
    obtain ⟨_,⟨f,_,rfl⟩,hf,l⟩ := Opens.isBasis_iff_nbhd.mp
      (Scheme.IsQuasiAffine.isBasis_basicOpen X) hx
    exact ⟨f,hf,l⟩

lemma unitEquiv [CompactSpace X] : Ample (unitLine X) ↔ Separates X := by
  constructor
  · intro h V x hx
    obtain ⟨_,_,s,_,W,_,hw,l,e⟩ := h V x hx
    have eq : W ⊓ ⊤ = X.basicOpen (s x) := e x
    rw [inf_top_eq] at eq
    exact ⟨s x,eq ▸ hw,eq ▸ l⟩
  · intro h V x hx
    have := quasi.mp h
    obtain ⟨_,⟨f,ha,rfl⟩,hf,l⟩ := Opens.isBasis_iff_nbhd.mp
      (Scheme.IsQuasiAffine.isBasis_basicOpen X) hx
    refine ⟨1,by decide,fun _ => f,?_,_,ha,hf,l,fun _ => inf_top_eq _⟩
    intro i j
    change v ⊤ f = (1 : X.functionField) ^ ((1 : ℕ) : ℤ) * v ⊤ f
    rw [one_zpow,one_mul]

lemma affEquiv [CompactSpace X] : SmallOpens X ↔
    ∃ f : Γ(X,⊤), Nonempty (X.basicOpen f) ∧ IsAffineOpen (X.basicOpen f) := by
  constructor
  · intro h
    obtain ⟨U,hu,hx⟩ := affAt (genericPoint X)
    obtain ⟨f,hf,l⟩ := h U ⟨⟨_,hx⟩⟩
    exact ⟨f,hf,affSub hu f l⟩
  · rintro ⟨f,hf,af⟩ V hv
    obtain ⟨⟨x,hx,hxf⟩⟩ := inter hv hf
    obtain ⟨g,l,hg⟩ := af.exists_basicOpen_le (V := V) ⟨x,hx⟩ hxf
    obtain ⟨n,hn⟩ := clearAll (unitLine X) f hf (fun _ => v _ g)
      (fun i j => (one_mul _).symm) (by
        intro i hi
        exact down (U := X.basicOpen f) ⟨g,rfl⟩ inf_le_right)
    obtain ⟨t,ht⟩ := hn x topNe
    change v ⊤ t = v ⊤ f ^ n * v _ g at ht
    change Γ(X,⊤) at t
    let i : X.basicOpen f ⟶ ⊤ := homOfLE le_top
    have eq : X.presheaf.map i.op t = (X.presheaf.map i.op f)^n * g := by
      apply X.germToFunctionField_injective _
      change v _ _ = v _ _
      rw [vr,ht,map_mul,map_pow,vr]
    refine ⟨f*t,(nz _).mpr ?_,?_⟩
    · rw [map_mul,ht]
      have h := (nz f).mp hf
      exact mul_ne_zero h (mul_ne_zero (pow_ne_zero _ h) ((nz g).mp ⟨⟨x,hg⟩⟩))
    · rw [X.basicOpen_mul,← X.basicOpen_res t i.op,eq,X.basicOpen_mul]
      exact inf_le_right.trans l


lemma mult (L : Line X) : HasDual L ↔ Nontrivial (Multipliers L) := by
  let P := fun s : ∀ i, Γ(X,L.U i) => ∀ (i j : X) (h : Nonempty ↥(L.U i ⊓ L.U j : X.Opens))
    (u : Γ(X,L.U i ⊓ L.U j)), valAt X _ h u = L.g i j →
      X.presheaf.map ((L.U i).infLELeft (L.U j)).op (s i) * u =
      X.presheaf.map ((L.U i).infLERight (L.U j)).op (s j)
  have iffP (s : ∀ i, Γ(X,L.U i)) : Glues L (-1) s ↔ P s := by
    have test (i j : X) (h : Nonempty (L.U i ⊓ L.U j : X.Opens))
        (u : Γ(X,L.U i ⊓ L.U j)) (hu : valAt X _ h u = L.g i j) :
        (X.presheaf.map ((L.U i).infLELeft (L.U j)).op (s i) * u =
          X.presheaf.map ((L.U i).infLERight (L.U j)).op (s j)) ↔
          coeff L s j = L.g j i ^ (-1 : ℤ) * coeff L s i := by
      have ui : Nonempty (L.U i) := ⟨⟨_,L.mem _⟩⟩
      have uj : Nonempty (L.U j) := ⟨⟨_,L.mem _⟩⟩
      have inj : Function.Injective (v (L.U i ⊓ L.U j)) := X.germToFunctionField_injective _
      change v _ u = _ at hu
      rw [← inj.eq_iff,map_mul,vr,vr,hu,invg,mul_comm,eq_comm]
      rfl
    constructor
    · intro g i j h u hu
      exact (test i j h u hu).mpr (g j i)
    · intro p i j
      have h := inter (U := L.U j) (V := L.U i) ⟨⟨_,L.mem _⟩⟩ ⟨⟨_,L.mem _⟩⟩
      obtain ⟨u,hu⟩ := L.reg j i h
      exact (test j i h u hu).mp (p j i h u hu)
  constructor
  · rintro ⟨s,g,i,hi⟩
    have z : P (fun _ => 0) := by
      intro i j h u _
      change (X.presheaf.map _).hom 0 * u = (X.presheaf.map _).hom 0
      rw [map_zero,map_zero,zero_mul]
    exact ⟨⟨⟨s,(iffP s).mp g⟩,⟨_,z⟩,fun e => hi (congrArg (fun m : Multipliers L => m.val i) e)⟩⟩
  · rintro ⟨⟨s,t,ne⟩⟩
    by_contra h
    have zero (u : Multipliers L) (i : X) : u.val i = 0 := by
      by_contra hu
      exact h ⟨u.val,(iffP _).mpr u.property,i,hu⟩
    exact ne (Subtype.ext (funext fun i => (zero s i).trans (zero t i).symm))

lemma glue (L : Line X) (n : ℤ) (s : ∀ i, Γ(X,L.U i)) (j : X) :
    Glues L n s ↔ ∃ a : X.functionField, ∀ i, coeff L s i = L.g i j ^ n * a := by
  constructor
  · exact fun h => ⟨_,fun i => h i j⟩
  · rintro ⟨a,h⟩ i k
    rw [h i,h k,← mul_assoc,← mul_zpow,L.cocycle]

lemma obs : Obstruction X ↔ ¬ SmallOpens X := by
  unfold SmallOpens Obstruction
  push Not
  constructor
  · rintro ⟨V,hv,h⟩
    exact ⟨V,hv,fun f hf l => (nz f).mp hf (by rw [h f l,map_zero])⟩
  · rintro ⟨V,hv,h⟩
    refine ⟨V,hv,fun f l => ?_⟩
    by_contra hf
    exact h f ((nz f).mpr (fun e => hf (X.germToFunctionField_injective _
      (e.trans (map_zero (v _)).symm)))) l

end OMA.Aux_mo_292414

open OMA.S_mo_292414 OMA.Aux_mo_292414

theorem OMA.solution : type_of% @OMA.S_mo_292414.main := by
  rintro X _ _ ⟨L,hL⟩
  refine ⟨unitEquiv,⟨?_,fun h => ⟨L,hL,dual h L⟩⟩,⟨?_,?_⟩,⟨?_,?_⟩,
    dual,quasi,affEquiv,mult,glue⟩
  · rintro ⟨M,h,d⟩
    exact small M h d
  · rintro ⟨M,_,d⟩
    exact obs.mpr fun h => d (dual h M)
  · exact fun h => ⟨L,hL,fun d => obs.mp h (small L hL d)⟩
  · exact fun h => obs.mpr fun s => h L hL (dual s L)
  · exact fun h M a d => obs.mp h (small M a d)

