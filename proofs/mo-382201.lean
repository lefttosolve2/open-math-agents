import OMAStatements.S_mo_382201
import Mathlib

open OMA.S_mo_382201
open scoped BigOperators

namespace OMA.P_mo_382201

variable {k H ι V W : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (A : FreeHopfAlgebra k H ι)

theorem list_sum {M : Type} [AddCommGroup M] (L : List ι) (g : ι → M) (hn : L.Nodup) :
    listSum (L.map g) = ∑ i ∈ L.toFinset, g i := by
  induction L with
  | nil => simp [listSum]
  | cons i L ih =>
    have h := List.nodup_cons.mp hn
    simp [listSum, ih h.2, Finset.sum_insert, h.1]

theorem finite_support {M : Type} [Zero M] {f : ι → M} (hf : HasFinSupp f) :
    (Function.support f).Finite := by
  obtain ⟨L, _, hL⟩ := hf
  exact L.toFinset.finite_toSet.subset (by simpa using hL)

theorem finite_coe {M : Type} [Zero M] (f : ι →₀ M) : HasFinSupp (⇑f) :=
  ⟨f.support.toList, f.support.nodup_toList, by simp [Finsupp.mem_support_iff]⟩

noncomputable def coord (h : H) : ι →₀ k :=
  Finsupp.ofSupportFinite (A.coord h) (finite_support (A.coord_fin h))

theorem basis (h : H) : ∑ i ∈ (coord A h).support, A.coord h i • A.e i = h := by
  simpa [list_sum _ _ (coord A h).support.nodup_toList] using
    A.basis_repr h (coord A h).support.toList (coord A h).support.nodup_toList
      (by simpa [Finsupp.mem_support_iff, coord, Finsupp.ofSupportFinite_coe])

noncomputable def vec (v : V) (h : H) : ι →₀ V :=
  Finsupp.ofSupportFinite (fun i => A.coord h i • v) <|
    (finite_support (A.coord_fin h)).subset (by
      intro i hi hz
      exact hi (by simp [hz]))

@[simp] theorem vec_apply (v : V) (h : H) (i : ι) : vec A v h i = A.coord h i • v := rfl

noncomputable def vecL (h : H) : V →ₗ[k] (ι →₀ V) where
  toFun v := vec A v h
  map_add' x y := by ext i; simp [smul_add]
  map_smul' c x := by ext i; simp [smul_smul, mul_comm]

noncomputable def vecR (v : V) : H →ₗ[k] (ι →₀ V) where
  toFun := vec A v
  map_add' x y := by ext i; simp [A.coord_add, add_smul]
  map_smul' c x := by ext i; simp [A.coord_smul, smul_smul]

@[simp] theorem vec_e (v : V) (i : ι) : vec A v (A.e i) = Finsupp.single i v := by
  ext j
  by_cases h : i = j <;> simp [A.coord_e, Finsupp.single_apply, h]

noncomputable def replace (P : H →ₗ[k] H) : (ι →₀ V) →ₗ[k] (ι →₀ V) :=
  Finsupp.lsum k (fun i => vecL A (P (A.e i)))

theorem replace_sum (P : H →ₗ[k] H) (f : ι →₀ V) (s : Finset ι) (hs : f.support ⊆ s) :
    replace A P f = ∑ i ∈ s, vec A (f i) (P (A.e i)) := by
  unfold replace
  rw [Finsupp.lsum_apply, Finsupp.sum_of_support_subset f hs]
  · rfl
  · exact fun i _ => (vecL A (P (A.e i))).map_zero

@[simp] theorem replace_vec (P : H →ₗ[k] H) (v : V) (h : H) :
    replace A P (vec A v h) = vec A v (P h) := by
  rw [replace_sum A P _ (coord A h).support]
  · conv_rhs => rw [← basis A h]
    simp only [map_sum, map_smul]
    change _ = vecR A v (∑ i ∈ (coord A h).support, A.coord h i • P (A.e i))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul]
    ext j
    simp [vecR, A.coord_smul, smul_smul, mul_comm]
  · intro i hi
    simp only [Finsupp.mem_support_iff, vec_apply] at hi ⊢
    exact fun hz => hi (by simp [show A.coord h i = 0 from hz])

def mulR (h : H) : H →ₗ[k] H where
  toFun x := x * h
  map_add' x y := add_mul x y h
  map_smul' c x := A.smul_mul c x h

def anti : H →ₗ[k] H where
  toFun := A.antipode
  map_add' := A.antipode_add
  map_smul' := A.antipode_smul

noncomputable def act (h : H) : (ι →₀ V) →ₗ[k] (ι →₀ V) := replace A (mulR A h)

@[simp] theorem act_vec (h x : H) (v : V) : act A h (vec A v x) = vec A v (x * h) :=
  replace_vec A (mulR A h) v x

theorem act_mul (f : ι →₀ V) (h x : H) : act A h (act A x f) = act A (x * h) f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i v => simp only [← vec_e A v i, act_vec, mul_assoc]

noncomputable def co (C : ComoduleStr A V) : V →ₗ[k] (ι →₀ V) where
  toFun v := Finsupp.ofSupportFinite (C.coact v) (finite_support (C.coact_fin v))
  map_add' x y := by ext i; exact C.coact_add x y i
  map_smul' c x := by ext i; exact C.coact_smul c x i

@[simp] theorem co_apply (C : ComoduleStr A V) (v : V) (i : ι) :
    co A C v i = C.coact v i := rfl

noncomputable def extend (C : ComoduleStr A V) (P : H →ₗ[k] H) :
    (ι →₀ V) →ₗ[k] (ι →₀ V) :=
  Finsupp.lsum k (fun i => act A (A.e i) ∘ₗ replace A P ∘ₗ co A C)

theorem extend_sum (C : ComoduleStr A V) (P : H →ₗ[k] H) (f : ι →₀ V)
    (s : Finset ι) (hs : f.support ⊆ s) :
    extend A C P f = ∑ i ∈ s, act A (A.e i) (replace A P (co A C (f i))) := by
  unfold extend
  rw [Finsupp.lsum_apply, Finsupp.sum_of_support_subset f hs]
  all_goals first | rfl | exact fun i _ => (act A (A.e i) ∘ₗ replace A P ∘ₗ co A C).map_zero

theorem act_add_right (x y : H) (f : ι →₀ V) :
    act A (x + y) f = act A x f + act A y f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, add_add_add_comm]
  | single i v =>
    simp only [← vec_e A v i, act_vec, mul_add]
    exact (vecR A v).map_add _ _

theorem act_smul_right (c : k) (x : H) (f : ι →₀ V) :
    act A (c • x) f = c • act A x f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, smul_add]
  | single i v =>
    simp only [← vec_e A v i, act_vec, mul_comm (A.e i), A.smul_mul]
    exact (vecR A v).map_smul _ _

noncomputable def actR (f : ι →₀ V) : H →ₗ[k] (ι →₀ V) where
  toFun h := act A h f
  map_add' x y := act_add_right A x y f
  map_smul' c x := act_smul_right A c x f

theorem extend_vec (C : ComoduleStr A V) (P : H →ₗ[k] H) (v : V) (h : H) :
    extend A C P (vec A v h) = act A h (replace A P (co A C v)) := by
  rw [extend_sum A C P _ (coord A h).support]
  · change _ = actR A (replace A P (co A C v)) h
    conv_rhs => rw [← basis A h]
    simp only [vec_apply, map_smul, map_sum]
    rfl
  · intro i hi
    simp only [Finsupp.mem_support_iff, vec_apply] at hi ⊢
    exact fun hz => hi (by simp [show A.coord h i = 0 from hz])

theorem extend_act (C : ComoduleStr A V) (P : H →ₗ[k] H) (f : ι →₀ V) (h : H) :
    extend A C P (act A h f) = act A h (extend A C P f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i v => simp only [← vec_e A v i, act_vec, extend_vec, act_mul]

theorem act_one (f : ι →₀ V) : act A 1 f = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i v => simp only [← vec_e A v i, act_vec, mul_one]

theorem replace_id (f : ι →₀ V) : replace A LinearMap.id f = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i v => simp only [← vec_e A v i, replace_vec, LinearMap.id_apply]

theorem counit_sum (C : ComoduleStr A V) (v : V) (s : Finset ι)
    (hs : (co A C v).support ⊆ s) :
    ∑ i ∈ s, A.counit (A.e i) • C.coact v i = v := by
  simpa [list_sum _ _ s.nodup_toList] using C.coact_counit v s.toList s.nodup_toList
    (fun i hi => Finset.mem_toList.mpr (hs (Finsupp.mem_support_iff.mpr hi)))

theorem coassoc_sum (C : ComoduleStr A V) (v : V) (s : Finset ι)
    (hs : (co A C v).support ⊆ s) (l : ι) :
    co A C (C.coact v l) = ∑ i ∈ s, vec A (C.coact v i) (A.comul (A.e i) l) := by
  ext j
  simpa [Finsupp.sum_apply, list_sum _ _ s.nodup_toList] using
    C.coact_coassoc v s.toList s.nodup_toList (fun i hi => Finset.mem_toList.mpr (hs (Finsupp.mem_support_iff.mpr hi))) j l

theorem extend_inverse (C : ComoduleStr A V) (P Q : H →ₗ[k] H)
    (hPQ : ∀ i (t : Finset ι), (∀ l, A.comul (A.e i) l ≠ 0 → l ∈ t) →
      ∑ l ∈ t, P (A.comul (A.e i) l) * Q (A.e l) = A.counit (A.e i) • (1 : H))
    (f : ι →₀ V) : extend A C P (extend A C Q f) = f := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single j v =>
    let s := (co A C v).support
    let t := s ∪ s.biUnion (fun i => (finite_support (A.comul_fin (A.e i))).toFinset)
    have hv : extend A C P (replace A Q (co A C v)) = vec A v 1 := by
      rw [replace_sum A Q _ t Finset.subset_union_left, map_sum]
      simp only [co_apply, extend_vec]
      have hrow (l : ι) :
          act A (Q (A.e l)) (replace A P (co A C (C.coact v l))) =
            ∑ i ∈ s, vec A (C.coact v i) (P (A.comul (A.e i) l) * Q (A.e l)) := by
        rw [coassoc_sum A C v s (by rfl) l]
        simp only [map_sum, replace_vec, act_vec]
      simp_rw [hrow]
      rw [Finset.sum_comm]
      calc
        _ = ∑ i ∈ s, vec A (C.coact v i) (A.counit (A.e i) • (1 : H)) := by
          apply Finset.sum_congr rfl
          intro i hi
          change (∑ l ∈ t, vecR A (C.coact v i) _) = _
          have ht (l : ι) (hl : A.comul (A.e i) l ≠ 0) : l ∈ t :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨i, hi, ((finite_support (A.comul_fin (A.e i))).mem_toFinset).mpr hl⟩)
          rw [← map_sum, hPQ i t ht] <;> rfl
        _ = vec A v 1 := by
          conv_rhs => rw [← counit_sum A C v s (by rfl)]
          change _ = vecL A 1 _
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ext l
          simp [vecL, A.coord_smul, smul_smul, mul_comm]
    rw [← vec_e A v j, extend_vec, extend_act, hv, act_vec, one_mul]

theorem inverse_left (C : ComoduleStr A V) (f : ι →₀ V) :
    extend A C (anti A) (extend A C LinearMap.id f) = f := by
  apply extend_inverse
  intro i t ht
  simpa [anti, list_sum _ _ t.nodup_toList] using
    A.antipode_left (A.e i) t.toList t.nodup_toList (by simpa using ht)

theorem inverse_right (C : ComoduleStr A V) (f : ι →₀ V) :
    extend A C LinearMap.id (extend A C (anti A) f) = f := by
  apply extend_inverse
  intro i t ht
  simpa [anti, list_sum _ _ t.nodup_toList] using
    A.antipode_right (A.e i) t.toList t.nodup_toList (by simpa using ht)

noncomputable def pack {M : Type} [Zero M] (f : ι → M) : ι →₀ M := by
  classical
  exact if hf : (Function.support f).Finite then Finsupp.ofSupportFinite f hf else 0

@[simp] theorem pack_coe {M : Type} [Zero M] (f : ι →₀ M) : pack (⇑f) = f := by
  classical
  ext i
  simp [pack, f.hasFiniteSupport, Finsupp.ofSupportFinite_coe]

theorem coe_pack {M : Type} [Zero M] (f : ι → M) (hf : HasFinSupp f) :
    ⇑(pack f) = f := by
  classical
  simp [pack, finite_support hf, Finsupp.ofSupportFinite_coe]

theorem act_list (f : ι →₀ V) (h : H) (L : List ι) (hn : L.Nodup)
    (hs : ∀ i, f i ≠ 0 → i ∈ L) :
    ⇑(act A h f) = rightActWith A L (⇑f) h := by
  funext j
  have hs' : f.support ⊆ L.toFinset := fun i hi => List.mem_toFinset.mpr (hs i (Finsupp.mem_support_iff.mp hi))
  simp [rightActWith, act, replace_sum A _ _ _ hs', list_sum _ _ hn, mulR, Finsupp.sum_apply]

noncomputable def descent (C : ComoduleStr A V) : DescentStr A V where
  toFun f := ⇑(extend A C LinearMap.id (pack f))
  invFun f := ⇑(extend A C (anti A) (pack f))
  fin f _ := finite_coe _
  inv_fin f _ := finite_coe _
  left_inv f hf := by rw [pack_coe, inverse_left, coe_pack _ hf]
  right_inv f hf := by rw [pack_coe, inverse_right, coe_pack _ hf]
  right_linear := by
    refine ⟨?_, ?_, ?_⟩
    · intro f g hf hg i
      rw [← coe_pack _ hf, ← coe_pack _ hg]
      change extend A C LinearMap.id (pack (⇑(pack f + pack g))) i = _
      rw [pack_coe]
      simp
    · intro c f hf i
      rw [← coe_pack _ hf]
      change extend A C LinearMap.id (pack (⇑(c • pack f))) i = _
      rw [pack_coe]
      simp
    · intro f L L' hn hs hn' hs' h j
      have hf : ⇑(pack f) = f := coe_pack _ ⟨L, hn, hs⟩
      rw [← hf] at hs hs'
      change (extend A C LinearMap.id (pack (rightActWith A L f h))) j =
        rightActWith A L' (⇑(extend A C LinearMap.id (pack f))) h j
      rw [← hf, ← act_list A _ _ _ hn hs, pack_coe, extend_act, pack_coe]
      rw [← act_list A _ _ _ hn' (by simpa only [pack_coe] using hs')]
  counit := by
    have hv (v : V) : ⇑(extend A C LinearMap.id (pack (tensorOne A v))) = C.coact v := by
      change ⇑(extend A C LinearMap.id (pack (⇑(vec A v 1)))) = _
      simp [extend_vec, replace_id, act_one]
      rfl
    simpa only [hv] using C.coact_counit
  cocycle := by
    have hv (v : V) : ⇑(extend A C LinearMap.id (pack (tensorOne A v))) = C.coact v := by
      change ⇑(extend A C LinearMap.id (pack (⇑(vec A v 1)))) = _
      simp [extend_vec, replace_id, act_one]
      rfl
    simpa only [hv] using C.coact_coassoc

theorem descent_co (C : ComoduleStr A V) (v : V) :
    (descent A C).toFun (tensorOne A v) = C.coact v := by
  change ⇑(extend A C LinearMap.id (pack (⇑(vec A v 1)))) = _
  simp [extend_vec, replace_id, act_one]
  rfl

noncomputable def liftD (D : DescentStr A V) : (ι →₀ V) →ₗ[k] (ι →₀ V) where
  toFun f := pack (D.toFun (⇑f))
  map_add' f g := by
    have hf := D.fin _ (finite_coe (f + g))
    ext i
    simp only [Finsupp.add_apply]
    rw [show (pack (D.toFun (⇑(f + g)))) i = D.toFun (⇑(f + g)) i
      from congrFun (coe_pack _ hf) i]
    rw [show (pack (D.toFun (⇑f))) i = D.toFun (⇑f) i
      from congrFun (coe_pack _ (D.fin _ (finite_coe f))) i]
    rw [show (pack (D.toFun (⇑g))) i = D.toFun (⇑g) i
      from congrFun (coe_pack _ (D.fin _ (finite_coe g))) i]
    exact D.right_linear.1 _ _ (finite_coe f) (finite_coe g) i
  map_smul' c f := by
    ext i
    simp only [RingHom.id_apply, Finsupp.smul_apply]
    rw [show (pack (D.toFun (⇑(c • f)))) i = D.toFun (⇑(c • f)) i
      from congrFun (coe_pack _ (D.fin _ (finite_coe (c • f)))) i]
    rw [show (pack (D.toFun (⇑f))) i = D.toFun (⇑f) i
      from congrFun (coe_pack _ (D.fin _ (finite_coe f))) i]
    exact D.right_linear.2.1 c _ (finite_coe f) i

theorem liftD_coe (D : DescentStr A V) (f : ι →₀ V) :
    ⇑(liftD A D f) = D.toFun (⇑f) :=
  coe_pack _ (D.fin _ (finite_coe f))

theorem liftD_act (D : DescentStr A V) (f : ι →₀ V) (h : H) :
    liftD A D (act A h f) = act A h (liftD A D f) := by
  obtain ⟨L, hn, hs⟩ := finite_coe f
  obtain ⟨L', hn', hs'⟩ := finite_coe (liftD A D f)
  have h' := act_list A (liftD A D f) h L' hn' hs'
  rw [liftD_coe] at h'
  apply DFunLike.coe_injective
  rw [liftD_coe, act_list A f h L hn hs, h']
  funext j
  exact D.right_linear.2.2 _ _ _ hn hs hn' (by simpa [liftD_coe] using hs') h j

theorem liftD_vec (D : DescentStr A V) (v : V) (h : H) :
    liftD A D (vec A v h) = act A h (liftD A D (vec A v 1)) := by
  rw [← liftD_act, act_vec, one_mul]

noncomputable def comodule (D : DescentStr A V) : ComoduleStr A V where
  coact v := D.toFun (tensorOne A v)
  coact_fin v := D.fin _ (finite_coe (vec A v 1))
  coact_add x y i := by
    have h := congrArg (fun f : ι →₀ V => f i) (((liftD A D).comp (vecL A 1)).map_add x y)
    change liftD A D (vec A (x+y) 1) i =
      liftD A D (vec A x 1) i + liftD A D (vec A y 1) i at h
    simpa only [show ∀ v : V, liftD A D (vec A v 1) i = D.toFun (tensorOne A v) i
      from fun v => congrFun (liftD_coe A D (vec A v 1)) i] using h
  coact_smul c x i := by
    have h := congrArg (fun f : ι →₀ V => f i) (((liftD A D).comp (vecL A 1)).map_smul c x)
    change liftD A D (vec A (c • x) 1) i = c • liftD A D (vec A x 1) i at h
    simpa only [show ∀ v : V, liftD A D (vec A v 1) i = D.toFun (tensorOne A v) i
      from fun v => congrFun (liftD_coe A D (vec A v 1)) i] using h
  coact_counit := D.counit
  coact_coassoc := D.cocycle

theorem liftD_unique (D E : DescentStr A V)
    (he : ∀ v, D.toFun (tensorOne A v) = E.toFun (tensorOne A v)) (f : ι →₀ V) :
    liftD A D f = liftD A E f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i v =>
    rw [← vec_e A v i, liftD_vec A D v (A.e i), liftD_vec A E v (A.e i)]
    congr 1
    apply DFunLike.coe_injective
    simp only [liftD_coe]
    exact he v

theorem descent_unique (D E : DescentStr A V)
    (he : ∀ v, D.toFun (tensorOne A v) = E.toFun (tensorOne A v))
    (f : ι → V) (hf : HasFinSupp f) :
    D.toFun f = E.toFun f ∧ D.invFun f = E.invFun f := by
  have ht (g : ι → V) (hg : HasFinSupp g) : D.toFun g = E.toFun g := by
    have h := congrArg (fun p : ι →₀ V => (⇑p : ι → V)) (liftD_unique A D E he (pack g))
    simpa only [liftD_coe, coe_pack _ hg] using h
  refine ⟨ht f hf, ?_⟩
  rw [← D.left_inv (E.invFun f) (E.inv_fin _ hf), ht _ (E.inv_fin _ hf), E.right_inv _ hf]

@[simp] theorem map_vec (F : V →ₗ[k] W) (v : V) (h : H) :
    Finsupp.mapRange.linearMap F (vec A v h) = vec A (F v) h := by
  ext i
  exact F.map_smul _ _

theorem map_act (F : V →ₗ[k] W) (g : ι →₀ V) (h : H) :
    Finsupp.mapRange.linearMap F (act A h g) =
      act A h (Finsupp.mapRange.linearMap F g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single i v => simp only [← vec_e A v i, act_vec, map_vec]

theorem hom_iff (CV : ComoduleStr A V) (CW : ComoduleStr A W)
    (DV : DescentStr A V) (DW : DescentStr A W)
    (hV : ∀ v, DV.toFun (tensorOne A v) = CV.coact v)
    (hW : ∀ w, DW.toFun (tensorOne A w) = CW.coact w) (f : V → W) :
    IsComoduleHom CV CW f ↔ IsDescentHom DV DW f := by
  constructor
  · rintro ⟨ha, hs, hc⟩
    let F : V →ₗ[k] W := { toFun := f, map_add' := ha, map_smul' := hs }
    have h (g : ι →₀ V) : liftD A DW (Finsupp.mapRange.linearMap F g) =
        Finsupp.mapRange.linearMap F (liftD A DV g) := by
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single i v =>
        rw [← vec_e A v i, map_vec, liftD_vec A DW (F v) (A.e i),
          liftD_vec A DV v (A.e i), map_act]
        congr 1
        apply DFunLike.coe_injective
        simp only [liftD_coe, show (⇑(vec A v 1) : ι → V) = tensorOne A v from rfl,
          show (⇑(vec A (F v) 1) : ι → W) = tensorOne A (F v) from rfl, hW]
        funext j
        change CW.coact (f v) j = f (liftD A DV (vec A v 1) j)
        rw [show liftD A DV (vec A v 1) j = CV.coact v j from
          congrFun ((liftD_coe A DV (vec A v 1)).trans (hV v)) j]
        exact hc v j
    refine ⟨ha, hs, ?_⟩
    intro g hg i
    have eqg := coe_pack g hg
    have he := congrFun (congrArg (fun p : ι →₀ W => (⇑p : ι → W)) (h (pack g))) i
    rw [liftD_coe] at he
    change DW.toFun (fun j => f (pack g j)) i = f (liftD A DV (pack g) i) at he
    rw [show liftD A DV (pack g) i = DV.toFun g i from
      congrFun ((liftD_coe A DV (pack g)).trans (congrArg DV.toFun eqg)) i] at he
    simpa only [eqg] using he
  · rintro ⟨ha, hs, hc⟩
    refine ⟨ha, hs, fun v i => ?_⟩
    have h : (fun j => f (tensorOne A v j)) = tensorOne A (f v) := by
      funext j
      exact hs _ _
    simpa only [h, hV, hW] using hc (tensorOne A v) (finite_coe (vec A v 1)) i

theorem span_zip (L : List V) (v : V)
    (hv : v ∈ Submodule.span k {x | x ∈ L}) :
    ∃ cs : List k, cs.length = L.length ∧ listSum (List.zipWith (· • ·) cs L) = v := by
  induction L generalizing v with
  | nil =>
    have h : v = 0 := by simpa using hv
    exact ⟨[], rfl, h.symm⟩
  | cons g L ih =>
    rw [show {x | x ∈ g :: L} = insert g {x | x ∈ L} from by
      ext x
      exact List.mem_cons] at hv
    obtain ⟨c, w, hw, rfl⟩ := Submodule.mem_span_insert.mp hv
    obtain ⟨cs, hl, he⟩ := ih w hw
    exact ⟨c :: cs, by simp [hl], by simp [listSum, he]⟩

noncomputable def generators (C : ComoduleStr A V) (s : Finset V) : Finset V := by
  classical
  exact s.biUnion (fun v => (co A C v).support.image (C.coact v))

noncomputable def generated (C : ComoduleStr A V) (s : Finset V) : Submodule k V :=
  Submodule.span k (generators A C s : Set V)

theorem co_mem (C : ComoduleStr A V) (s : Finset V) {v : V} (hv : v ∈ s) (i : ι) :
    C.coact v i ∈ generated A C s := by
  classical
  by_cases h : C.coact v i = 0
  · rw [h]; exact (generated A C s).zero_mem
  · apply Submodule.subset_span
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr
      ⟨i, Finsupp.mem_support_iff.mpr h, rfl⟩⟩

theorem gen_sub (C : ComoduleStr A V) (s : Finset V) :
    IsSubcomodule C (fun x => x ∈ generated A C s) := by
  classical
  let M := generated A C s
  refine ⟨M.zero_mem, fun _ _ => M.add_mem, fun c _ => M.smul_mem c, ?_⟩
  intro x j hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.mp (show y ∈ generators A C s from hy)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    let t := (co A C v).support
    have he := C.coact_coassoc v t.toList t.nodup_toList
      (fun l hl => Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr hl)) j i
    rw [he, list_sum _ _ t.nodup_toList]
    simp only [Finset.toList_toFinset]
    exact M.sum_mem fun l _ => M.smul_mem _ (co_mem A C s hv l)
  · rw [show C.coact 0 j = 0 from congrArg (fun f : ι →₀ V => f j) ((co A C).map_zero)]
    exact M.zero_mem
  · intro x y _ _ hx hy
    rw [C.coact_add]
    exact M.add_mem hx hy
  · intro c x _ hx
    rw [C.coact_smul]
    exact M.smul_mem c hx

theorem gen_mem (C : ComoduleStr A V) (s : Finset V) {v : V} (hv : v ∈ s) :
    v ∈ generated A C s := by
  rw [← counit_sum A C v (co A C v).support (by rfl)]
  exact (generated A C s).sum_mem fun i _ =>
    (generated A C s).smul_mem _ (co_mem A C s hv i)

theorem gen_finite (C : ComoduleStr A V) (s : Finset V) :
    IsFinSpanned (k := k) (fun x => x ∈ generated A C s) := by
  refine ⟨(generators A C s).toList, ?_, ?_⟩
  · intro g hg
    exact Submodule.subset_span (by simpa using hg)
  · intro v hv
    exact span_zip _ v (by simpa [generated] using hv)

theorem gen_mono (C : ComoduleStr A V) {s t : Finset V} (h : s ⊆ t) :
    generated A C s ≤ generated A C t := by
  classical
  apply Submodule.span_mono
  intro x hx
  obtain ⟨v, hv, he⟩ := Finset.mem_biUnion.mp (show x ∈ generators A C s from hx)
  exact Finset.mem_biUnion.mpr ⟨v, h hv, he⟩

theorem compact_iff (C : ComoduleStr A V) :
    IsCompactComodule C ↔ IsFinGenModule k V := by
  classical
  constructor
  · intro hc
    obtain ⟨s, hs⟩ := hc V C (Finset V) ⟨∅⟩ (fun s x => x ∈ generated A C s)
      (gen_sub A C)
      (fun s t => ⟨s ∪ t, fun _ hx => gen_mono A C Finset.subset_union_left hx,
        fun _ hx => gen_mono A C Finset.subset_union_right hx⟩)
      (fun x => ⟨{x}, gen_mem A C {x} (Finset.mem_singleton_self x)⟩)
      id ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨L, _, hL⟩ := gen_finite A C s
    exact ⟨L, fun v => hL v (hs v)⟩
  · rintro ⟨L, hL⟩ W _ _ CW J hJ sub hsub hdir hun f ⟨ha, hs, _⟩
    have hj : ∃ j, ∀ g ∈ L, sub j (f g) := by
      clear hL
      induction L with
      | nil =>
        obtain ⟨j⟩ := hJ
        exact ⟨j, by simp⟩
      | cons g L ih =>
        obtain ⟨j, hj⟩ := ih
        obtain ⟨l, hl⟩ := hun (f g)
        obtain ⟨t, ht, ht'⟩ := hdir j l
        exact ⟨t, by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ht' _ hl
          · exact ht _ (hj _ hx)⟩
    obtain ⟨j, hj⟩ := hj
    refine ⟨j, fun v => ?_⟩
    obtain ⟨cs, hlen, he⟩ := hL v
    rw [← he]
    clear hL he hlen
    have h0 : f 0 = 0 := by simpa using hs 0 0
    induction L generalizing cs with
    | nil => simpa [listSum, h0] using (hsub j).1
    | cons g L ih =>
      cases cs with
      | nil => simpa [listSum, h0] using (hsub j).1
      | cons c cs =>
        change sub j (f (c • g + listSum (List.zipWith (· • ·) cs L)))
        rw [ha, hs]
        exact (hsub j).2.1 _ _ ((hsub j).2.2.1 _ _ (hj _ (by simp)))
          (ih (fun x hx => hj x (by simp [hx])) cs)

end OMA.P_mo_382201

open OMA.P_mo_382201

theorem OMA.solution : type_of% @OMA.S_mo_382201.main := by
  classical
  intro k H ι _ _ _ _ A
  refine ⟨?_, fun V _ _ C => compact_iff A C, ?_, ?_, ?_⟩
  · intro V _ _ C v
    exact ⟨fun x => x ∈ generated A C {v}, gen_sub A C _, gen_finite A C _,
      gen_mem A C _ (Finset.mem_singleton_self v)⟩
  · intro V _ _
    exact ⟨fun C => ⟨descent A C, descent_co A C⟩, fun D => ⟨comodule A D, fun _ => rfl⟩,
      descent_unique A⟩
  · intro V W _ _ _ _ CV CW DV DW
    exact hom_iff A CV CW DV DW
  · intro V _ _ d lo hi _ _
    refine ⟨?_, ?_⟩
    · intro C hc
      refine ⟨fun n => descent A (C n), fun n => descent_co A (C n), ?_, ?_⟩
      · intro n
        exact (hom_iff A _ _ _ _ (descent_co A _) (descent_co A _) _).mp (hc n)
      · exact forall_congr' fun n => compact_iff A (C n)
    · intro D hd
      refine ⟨fun n => comodule A (D n), fun _ _ => rfl, ?_, ?_⟩
      · intro n
        exact (hom_iff A _ _ _ _ (fun _ => rfl) (fun _ => rfl) _).mpr (hd n)
      · exact forall_congr' fun n => compact_iff A (comodule A (D n))
