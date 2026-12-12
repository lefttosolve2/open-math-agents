import OMAStatements.S_mo_382201
import Mathlib

-- Problem: mo-382201
-- Upstream: https://mathoverflow.net/questions/382201
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_382201
open OMA.S_mo_382201
variable {k H ι V W : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {A : FreeHopfAlgebra k H ι}

lemma ls (l : List V) : listSum l = l.sum := by
  induction l <;> simp_all [listSum]

def sp (k : Type) [CommRing k] [Module k V] (l : List V) :=
  Submodule.span k {x | x ∈ l}

lemma comb (l : List V) (x : V) (hx : x ∈ sp k l) :
    ∃ cs : List k, cs.length = l.length ∧ listSum (List.zipWith (· • ·) cs l) = x := by
  induction l generalizing x with
  | nil =>
    simp [sp] at hx
    exact ⟨[], rfl, by simp [listSum, hx]⟩
  | cons a l ih =>
    change x ∈ Submodule.span k {y | y ∈ a :: l} at hx
    simp only [List.mem_cons] at hx
    change x ∈ Submodule.span k (insert a {y | y ∈ l}) at hx
    rw [Submodule.mem_span_insert] at hx
    obtain ⟨c,y,hy,rfl⟩ := hx
    obtain ⟨cs,hcs,rfl⟩ := ih y hy
    exact ⟨c :: cs, by simp [hcs], rfl⟩

lemma stable (C : ComoduleStr A V) (l : List V) :
    IsSubcomodule C (fun x => x ∈ sp k l) ↔
      ∀ x ∈ l, ∀ i, C.coact x i ∈ sp k l := by
  constructor
  · exact fun h x hx i => h.2.2.2 x i (Submodule.subset_span hx)
  intro h
  refine ⟨(sp k l).zero_mem, fun _ _ => (sp k l).add_mem,
    fun c _ => (sp k l).smul_mem c, ?_⟩
  intro x i hx
  change x ∈ Submodule.span k {y | y ∈ l} at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy i
  | zero => simpa using (show C.coact ((0:k) • (0:V)) i ∈ sp k l by
      rw [C.coact_smul, zero_smul]; exact (sp k l).zero_mem)
  | add x y _ _ u v => rw [C.coact_add]; exact (sp k l).add_mem u v
  | smul c x _ u => rw [C.coact_smul]; exact (sp k l).smul_mem c u

lemma localGen (C : ComoduleStr A V) (v : V) :
    ∃ l : List V, IsSubcomodule C (fun x => x ∈ sp k l) ∧ v ∈ sp k l := by
  obtain ⟨L,n,s⟩ := C.coact_fin v
  let l := L.map (C.coact v)
  have aux (f : ι → k) : listSum (L.map fun i => f i • C.coact v i) ∈ sp k l := by
    rw [ls]
    apply list_sum_mem
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (sp k l).smul_mem _ (Submodule.subset_span (List.mem_map_of_mem hi))
  refine ⟨l, (stable C l).mpr ?_, C.coact_counit v L n s ▸ aux (fun i => A.counit (A.e i))⟩
  intro x hx i
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  rw [C.coact_coassoc v L n s]
  apply aux

lemma compact (C : ComoduleStr A V) : IsCompactComodule C ↔ IsFinGenModule k V := by
  constructor
  · intro h
    let J := {l : List V // IsSubcomodule C (fun x => x ∈ sp k l)}
    have cover (v : V) : ∃ j : J, v ∈ sp k j.val := by
      obtain ⟨l,u,w⟩ := localGen C v
      exact ⟨⟨l,u⟩,w⟩
    obtain ⟨j,_⟩ := cover 0
    have dir (a b : J) : ∃ c : J, (∀ x ∈ sp k a.val, x ∈ sp k c.val) ∧
        (∀ x ∈ sp k b.val, x ∈ sp k c.val) := by
      have u : sp k a.val ≤ sp k (a.val ++ b.val) :=
        Submodule.span_mono (fun _ hx => List.mem_append_left _ hx)
      have w : sp k b.val ≤ sp k (a.val ++ b.val) :=
        Submodule.span_mono (fun _ hx => List.mem_append_right _ hx)
      refine ⟨⟨_, (stable C (a.val ++ b.val)).mpr ?_⟩, fun _ => @u _, fun _ => @w _⟩
      intro x hx i
      rcases List.mem_append.mp hx with ha|hb
      · exact u ((stable C _).mp a.property x ha i)
      · exact w ((stable C _).mp b.property x hb i)
    obtain ⟨b,hb⟩ := h V C J ⟨j⟩ (fun a x => x ∈ sp k a.val) (fun a => a.property)
      dir cover id ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    exact ⟨b.val, fun v => comb _ v (hb v)⟩
  rintro ⟨l,hl⟩ W _ _ D J ne sub hs hd hc f hf
  have bound (g : List V) : ∃ j, ∀ x ∈ g, sub j (f x) := by
    induction g with
    | nil => exact ⟨ne.some, by simp⟩
    | cons x g ih =>
      obtain ⟨i,hi⟩ := hc (f x)
      obtain ⟨j,hj⟩ := ih
      obtain ⟨b,u,w⟩ := hd i j
      refine ⟨b, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl|h
      · exact u _ hi
      exact w _ (hj y h)
  obtain ⟨j,hj⟩ := bound l
  refine ⟨j, fun v => ?_⟩
  obtain ⟨cs,len,rfl⟩ := hl v
  clear len
  clear hl
  induction l generalizing cs with
  | nil =>
    simp [listSum]
    simpa using (show sub j (f ((0:k) • (0:V))) by rw [hf.2.1, zero_smul]; exact (hs j).1)
  | cons x l ih =>
    cases cs with
    | nil =>
      simpa [listSum] using (show sub j (f ((0:k) • (0:V))) by
        rw [hf.2.1, zero_smul]; exact (hs j).1)
    | cons c cs =>
      simp only [List.zipWith_cons_cons, listSum, hf.1, hf.2.1]
      exact (hs j).2.1 _ _ ((hs j).2.2.1 _ _ (hj x (by simp)))
        (ih (fun y hy => hj y (by simp [hy])) cs)

lemma sumL {B : Type} [AddCommGroup B] (l : List ι) (n : l.Nodup) (f : ι → B) :
    listSum (l.map f) = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp n
    simp [listSum, ih n, Finset.sum_insert, h]

def supp (s : Finset ι) (f : ι → V) := ∀ i, i ∉ s → f i = 0

lemma getS {f : ι → V} (h : HasFinSupp f) : ∃ s, supp s f := by
  obtain ⟨l,_,u⟩ := h
  exact ⟨l.toFinset, fun i hi => Classical.byContradiction fun hn => hi (List.mem_toFinset.mpr (u i hn))⟩

omit [DecidableEq ι] in
lemma finS {s : Finset ι} {f : ι → V} (h : supp s f) : HasFinSupp f :=
  ⟨s.toList, s.nodup_toList, fun i hi => Finset.mem_toList.mpr (Classical.byContradiction fun hn => hi (h i hn))⟩

lemma fadd {f g : ι → V} (h : HasFinSupp f) (u : HasFinSupp g) : HasFinSupp (f+g) := by
  obtain ⟨s,hs⟩ := getS h
  obtain ⟨t,ht⟩ := getS u
  apply finS (s := s ∪ t)
  intro i hi
  simp only [Finset.mem_union, not_or] at hi
  simp [hs i hi.1, ht i hi.2]

omit [DecidableEq ι] in
lemma fzero : HasFinSupp (0 : ι → V) := ⟨[], by simp, by simp⟩

lemma fsum (s : Finset ι) (f : ι → ι → V) (h : ∀ i, HasFinSupp (f i)) :
    HasFinSupp (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (fzero (ι := ι) (V := V))
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact fadd (h a) ih

structure Lin (k : Type) [CommRing k] [Module k V] [Module k W]
    (T : (ι → V) → ι → W) : Prop where
  add : ∀ f g, HasFinSupp f → HasFinSupp g → T (f+g) = T f + T g
  sm : ∀ (c : k) f, HasFinSupp f → T (c • f) = c • T f

lemma Lin.sum {T : (ι → V) → ι → W} (t : Lin k T)
    (s : Finset ι) (f : ι → ι → V) (h : ∀ i, HasFinSupp (f i)) :
    T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using t.sm 0 0 fzero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      t.add _ _ (h a) (fsum s f h), ih]

def p (A : FreeHopfAlgebra k H ι) (v : V) (h : H) (i : ι) := A.coord h i • v

lemma pf (A : FreeHopfAlgebra k H ι) (v : V) (h : H) : HasFinSupp (p A v h) := by
  obtain ⟨s,hs⟩ := getS (A.coord_fin h)
  apply finS (s := s)
  intro i hi
  simp [p, hs i hi]

lemma decomp (A : FreeHopfAlgebra k H ι) {s : Finset ι} {f : ι → V} (u : supp s f) :
    ∑ i ∈ s, p A (f i) (A.e i) = f := by
  funext j
  by_cases hj : j ∈ s
  · simp [Finset.sum_apply, p, A.coord_e, ite_smul, hj]
  · simp [Finset.sum_apply, p, A.coord_e, ite_smul, hj, u j hj]

noncomputable def extF (B : ι → V →ₗ[k] (ι → W)) (f : ι → V) :=
  ∑ᶠ i, B i (f i)

omit [DecidableEq ι] in
lemma extS (B : ι → V →ₗ[k] (ι → W)) {s : Finset ι} {f : ι → V} (u : supp s f) :
    extF B f = ∑ i ∈ s, B i (f i) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact Classical.byContradiction fun hn => hi (by simp [u i hn])

lemma extLin (B : ι → V →ₗ[k] (ι → W)) : Lin k (extF B) := by
  constructor
  · intro f g hf hg
    obtain ⟨s,hs⟩ := getS hf
    obtain ⟨t,ht⟩ := getS hg
    have a : supp (s ∪ t) f := fun i hi => hs i (fun h => hi (Finset.mem_union_left _ h))
    have b : supp (s ∪ t) g := fun i hi => ht i (fun h => hi (Finset.mem_union_right _ h))
    rw [extS B (show supp (s ∪ t) (f+g) from fun i hi => by simp [a i hi,b i hi]),
      extS B a, extS B b]
    simp [Finset.sum_add_distrib]
  · intro c f hf
    obtain ⟨s,hs⟩ := getS hf
    rw [extS B (show supp s (c • f) from fun i hi => by simp [hs i hi]), extS B hs]
    simp [Finset.smul_sum]

noncomputable section
variable (A)
def pureL : H →ₗ[k] V →ₗ[k] (ι → V) where
  toFun h := {
    toFun := fun v => p A v h
    map_add' := by intros; ext; simp [p, smul_add]
    map_smul' := by intros; ext; exact smul_comm _ _ _ }
  map_add' := by intros; ext; simp [p, A.coord_add, add_smul]
  map_smul' := by intros; ext; simp [p, A.coord_smul, mul_smul]

def liftF (B : H →ₗ[k] V →ₗ[k] (ι → W)) := extF (fun i => B (A.e i))

lemma liftP (B : H →ₗ[k] V →ₗ[k] (ι → W)) (v : V) (h : H) :
    liftF A B (p A v h) = B h v := by
  obtain ⟨l,n,u⟩ := A.coord_fin h
  have a := A.basis_repr h l n u
  rw [sumL _ n] at a
  unfold liftF
  rw [extS _ (s := l.toFinset) (f := p A v h) (by
    intro i hi
    have z : A.coord h i = 0 := Classical.byContradiction fun hn => hi (List.mem_toFinset.mpr (u i hn))
    simp [p,z])]
  have b := congrArg (fun x => B x v) a
  simpa [p, map_sum, LinearMap.sum_apply] using b

def mulR (A : FreeHopfAlgebra k H ι) (h : H) : H →ₗ[k] H where
  toFun x := x * h
  map_add' := by intros; rw [add_mul]
  map_smul' := by intros; exact A.smul_mul .. 

variable {A}
def E (A : FreeHopfAlgebra k H ι) (F : H →ₗ[k] H) : (ι → V) → ι → V :=
  liftF A ((pureL A).comp F)

lemma ep (A : FreeHopfAlgebra k H ι) (F : H →ₗ[k] H) (v : V) (h : H) :
    E A F (p A v h) = p A v (F h) := liftP A _ v h

lemma es (A : FreeHopfAlgebra k H ι) (F : H →ₗ[k] H) {s : Finset ι}
    {f : ι → V} (u : supp s f) :
    E A F f = ∑ i ∈ s, p A (f i) (F (A.e i)) :=
  extS (fun i => pureL A (F (A.e i))) u

lemma ef (A : FreeHopfAlgebra k H ι) (F : H →ₗ[k] H) {f : ι → V}
    (u : HasFinSupp f) : HasFinSupp (E A F f) := by
  obtain ⟨s,h⟩ := getS u
  rw [es A F h]
  exact fsum _ _ (fun i => pf ..)

lemma el (A : FreeHopfAlgebra k H ι) (F : H →ₗ[k] H) :
    Lin k (E (V := V) A F) := extLin (fun i => pureL A (F (A.e i)))

lemma act (A : FreeHopfAlgebra k H ι) (l : List ι) (f : ι → V)
    (n : l.Nodup) (u : ∀ i, f i ≠ 0 → i ∈ l) (h : H) :
    rightActWith A l f h = E A (mulR A h) f := by
  rw [es A _ (show supp l.toFinset f from fun i hi =>
    Classical.byContradiction fun hn => hi (List.mem_toFinset.mpr (u i hn)))]
  funext j
  rw [rightActWith, sumL _ n, Finset.sum_apply]
  rfl

variable (C : ComoduleStr A V) (F G : H →ₗ[k] H)
def block : H →ₗ[k] V →ₗ[k] (ι → V) where
  toFun h := {
    toFun := fun v => E A ((mulR A h).comp F) (C.coact v)
    map_add' := by
      intro x y
      rw [show C.coact (x+y) = C.coact x + C.coact y from funext (C.coact_add x y)]
      exact (el A _).add _ _ (C.coact_fin x) (C.coact_fin y)
    map_smul' := by
      intro c x
      rw [show C.coact (c • x) = c • C.coact x from funext (C.coact_smul c x)]
      exact (el A _).sm _ _ (C.coact_fin x) }
  map_add' := by
    intro h g
    apply LinearMap.ext
    intro v
    obtain ⟨s,u⟩ := getS (C.coact_fin v)
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, es A _ u,
      LinearMap.comp_apply, mulR, mul_add]
    ext
    simp [Finset.sum_apply, p, A.coord_add, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c h
    apply LinearMap.ext
    intro v
    obtain ⟨s,u⟩ := getS (C.coact_fin v)
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      es A _ u, LinearMap.comp_apply, mulR]
    ext
    simp [Finset.sum_apply, p, mul_comm _ (c • h), A.smul_mul, A.coord_smul,
      mul_smul, Finset.smul_sum, mul_comm h]

def T := liftF A (block C F)

lemma tp (v : V) (h : H) :
    T C F (p A v h) = E A ((mulR A h).comp F) (C.coact v) :=
  liftP A (block C F) v h

lemma tl : Lin k (T C F) := extLin (fun i => block C F (A.e i))

lemma tf (f : ι → V) (hf : HasFinSupp f) : HasFinSupp (T C F f) := by
  obtain ⟨s,u⟩ := getS hf
  unfold T liftF
  rw [extS _ u]
  exact fsum _ _ (fun i => ef A _ (C.coact_fin _))

lemma commT (h : H) (f : ι → V) (hf : HasFinSupp f) :
    T C F (E A (mulR A h) f) = E A (mulR A h) (T C F f) := by
  obtain ⟨s,u⟩ := getS hf
  rw [es A _ u]
  have z : T C F f = ∑ i ∈ s, T C F (p A (f i) (A.e i)) := by
    rw [← (tl C F).sum _ _ (fun i => pf ..), decomp A u]
  rw [z, (tl C F).sum _ _ (fun i => pf ..),
    (el A _).sum _ _ (fun i => tf C F _ (pf ..))]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨t,w⟩ := getS (C.coact_fin (f i))
  rw [tp, tp, es A _ w, es A _ w, (el A _).sum _ _ (fun j => pf ..)]
  simp [ep, mulR, mul_assoc]

def anti (A : FreeHopfAlgebra k H ι) : H →ₗ[k] H where
  toFun := A.antipode
  map_add' := A.antipode_add
  map_smul' := A.antipode_smul

def law (A : FreeHopfAlgebra k H ι) (F G : H →ₗ[k] H) :=
  ∀ (h : H) (l : List ι), l.Nodup → (∀ i, A.comul h i ≠ 0 → i ∈ l) →
    listSum (l.map fun i => F (A.comul h i) * G (A.e i)) = A.counit h • (1 : H)

lemma invOne (a : law A F G) (v : V) :
    T C F (E A G (C.coact v)) = p A v 1 := by
  obtain ⟨l,n,u⟩ := C.coact_fin v
  let s := l.toFinset
  have b : supp s (C.coact v) := fun i hi =>
    Classical.byContradiction fun hn => hi (List.mem_toFinset.mpr (u i hn))
  choose t ht using fun i => getS (A.comul_fin (A.e i))
  let r := s ∪ s.biUnion t
  have d : supp r (C.coact v) := fun i hi => b i (fun h => hi (Finset.mem_union_left _ h))
  have co (j : ι) : C.coact (C.coact v j) =
      ∑ i ∈ s, p A (C.coact v i) (A.comul (A.e i) j) := by
    funext x
    rw [C.coact_coassoc v l n u x j, sumL _ n, Finset.sum_apply]
    rfl
  have ant (i : ι) (hi : i ∈ s) :
      ∑ j ∈ r, F (A.comul (A.e i) j) * G (A.e j) = A.counit (A.e i) • (1:H) := by
    have e := a (A.e i) r.toList r.nodup_toList (fun j hj =>
      Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,hi,Classical.byContradiction fun hn => hj (ht i j hn)⟩)))
    rw [sumL _ r.nodup_toList, Finset.toList_toFinset] at e
    exact e
  rw [es A _ d, (tl C F).sum _ _ (fun j => pf ..)]
  have step (j : ι) : T C F (p A (C.coact v j) (G (A.e j))) =
      ∑ i ∈ s, p A (C.coact v i) (F (A.comul (A.e i) j) * G (A.e j)) := by
    rw [tp, co, (el A _).sum _ _ (fun i => pf ..)]
    simp [ep, mulR]
  simp_rw [step]
  rw [Finset.sum_comm]
  have coun := C.coact_counit v l n u
  rw [sumL _ n] at coun
  calc
    _ = ∑ i ∈ s, pureL A (1:H) (A.counit (A.e i) • C.coact v i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have q := congrArg (fun h => pureL A h (C.coact v i)) (ant i hi)
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply] at q
      rw [map_smul]
      exact q
    _ = _ := by rw [← map_sum]; exact congrArg (pureL A (1:H)) coun

lemma unitT (v : V) : T C F (p A v 1) = E A F (C.coact v) := by
  rw [tp, show (mulR A 1).comp F = F by ext; simp [mulR]]

lemma invT (a : law A F G) (f : ι → V) (hf : HasFinSupp f) :
    T C F (T C G f) = f := by
  obtain ⟨s,u⟩ := getS hf
  conv => lhs; rw [← decomp A u]
  rw [(tl C G).sum _ _ (fun i => pf ..), (tl C F).sum _ _ (fun i => tf C G _ (pf ..))]
  refine Eq.trans (Finset.sum_congr rfl ?_) (decomp A u)
  intro i _
  have q (v : V) (h : H) : E A (mulR A h) (p A v 1) = p A v h := by
    rw [ep]; simp [mulR]
  conv => lhs; rw [← q (f i) (A.e i)]
  rw [commT C G _ _ (pf ..), commT C F _ _ (tf C G _ (pf ..)), unitT, invOne C F G a, q]

lemma toD (C : ComoduleStr A V) :
    ∃ D : DescentStr A V, ∀ v, D.toFun (tensorOne A v) = C.coact v := by
  have eq (v : V) : T C LinearMap.id (tensorOne A v) = C.coact v := by
    obtain ⟨s,u⟩ := getS (C.coact_fin v)
    change T C _ (p A v 1) = _
    rw [unitT, es A _ u]
    exact decomp A u
  refine ⟨{
    toFun := T C LinearMap.id
    invFun := T C (anti A)
    fin := tf C _
    inv_fin := tf C _
    left_inv := invT C _ _ A.antipode_left
    right_inv := invT C _ _ A.antipode_right
    right_linear := ?_
    counit := ?_
    cocycle := ?_ }, eq⟩
  · refine ⟨fun f g hf hg i => congrFun ((tl C _).add f g hf hg) i,
      fun c f hf i => congrFun ((tl C _).sm c f hf) i, ?_⟩
    intro f l m n u o w h j
    rw [act A l f n u h, act A m _ o w h, commT C _ h f ⟨l,n,u⟩]
  · simp only [eq]
    exact C.coact_counit
  · simp only [eq]
    exact C.coact_coassoc

variable (D : DescentStr A V)
lemma dl : Lin k D.toFun :=
  ⟨fun f g hf hg => funext (D.right_linear.1 f g hf hg),
   fun c f hf => funext (D.right_linear.2.1 c f hf)⟩

lemma toC (D : DescentStr A V) :
    ∃ C : ComoduleStr A V, ∀ v, C.coact v = D.toFun (tensorOne A v) := by
  refine ⟨{
    coact := fun v => D.toFun (tensorOne A v)
    coact_fin := fun v => D.fin _ (pf A v 1)
    coact_add := ?_
    coact_smul := ?_
    coact_counit := D.counit
    coact_coassoc := D.cocycle }, fun v => rfl⟩
  · intro x y i
    change D.toFun (pureL A 1 (x+y)) i = _
    rw [map_add]
    exact congrFun ((dl D).add _ _ (pf A x 1) (pf A y 1)) i
  · intro c x i
    change D.toFun (pureL A 1 (c • x)) i = _
    rw [map_smul]
    exact congrFun ((dl D).sm c _ (pf A x 1)) i

lemma dp (v : V) (h : H) :
    D.toFun (p A v h) = E A (mulR A h) (D.toFun (tensorOne A v)) := by
  have fin : HasFinSupp (tensorOne A v) := pf A v 1
  obtain ⟨m,o,w⟩ := D.fin _ fin
  obtain ⟨l,n,u⟩ := fin
  have q := funext (D.right_linear.2.2 _ l m n u o w h)
  rw [act A l _ n u h, act A m _ o w h] at q
  have z : E A (mulR A h) (tensorOne A v) = p A v h := by
    change E A _ (p A v 1) = _
    rw [ep]; simp [mulR]
  rw [z] at q
  exact q

lemma uniq (B : DescentStr A V)
    (e : ∀ v, D.toFun (tensorOne A v) = B.toFun (tensorOne A v)) :
    ∀ f, HasFinSupp f → D.toFun f = B.toFun f ∧ D.invFun f = B.invFun f := by
  have same (f : ι → V) (hf : HasFinSupp f) : D.toFun f = B.toFun f := by
    obtain ⟨s,u⟩ := getS hf
    rw [← decomp A u, (dl D).sum _ _ (fun i => pf ..), (dl B).sum _ _ (fun i => pf ..)]
    simp_rw [dp, e]
  intro f hf
  refine ⟨same f hf, ?_⟩
  have q := B.left_inv _ (D.inv_fin f hf)
  rw [← same _ (D.inv_fin f hf), D.right_inv f hf] at q
  exact q.symm

def post (f : V →ₗ[k] W) : (ι → V) →ₗ[k] (ι → W) where
  toFun g i := f (g i)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma postP (A : FreeHopfAlgebra k H ι) (f : V →ₗ[k] W) (v : V) (h : H) :
    post f (p A v h) = p A (f v) h := by
  ext; simp [post,p]

lemma postE (A : FreeHopfAlgebra k H ι) (f : V →ₗ[k] W) (g : ι → V)
    (hg : HasFinSupp g) (F : H →ₗ[k] H) :
    post f (E A F g) = E A F (post f g) := by
  obtain ⟨s,u⟩ := getS hg
  have z : supp s (post f g) := fun i hi => by simp [post,u i hi]
  rw [es A _ u, es A _ z, map_sum]
  simp_rw [postP]
  rfl

lemma hom (C : ComoduleStr A V) (B : ComoduleStr A W)
    (D : DescentStr A V) (R : DescentStr A W)
    (e : ∀ v, D.toFun (tensorOne A v) = C.coact v)
    (q : ∀ w, R.toFun (tensorOne A w) = B.coact w)
    (f : V → W) : IsComoduleHom C B f ↔ IsDescentHom D R f := by
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,?_⟩
    let m : V →ₗ[k] W := ⟨⟨f,a⟩,b⟩
    intro g hg i
    suffices R.toFun (post m g) = post m (D.toFun g) from congrFun this i
    obtain ⟨s,u⟩ := getS hg
    rw [← decomp A u, map_sum, (dl D).sum _ _ (fun j => pf ..), map_sum]
    simp_rw [postP]
    rw [(dl R).sum _ _ (fun j => pf ..)]
    apply Finset.sum_congr rfl
    intro j _
    rw [dp, dp, q, e, postE A m _ (C.coact_fin _)]
    exact congrArg (E A _) (funext (c (g j)))
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,?_⟩
    intro v i
    rw [← q, ← e, ← c (tensorOne A v) (pf A v 1)]
    have z : (fun j => f (tensorOne A v j)) = tensorOne A (f v) :=
      funext fun j => b _ _
    rw [z]

end
end OMA.Aux_mo_382201

open OMA.S_mo_382201 OMA.Aux_mo_382201

theorem OMA.solution : type_of% @OMA.S_mo_382201.main := by
  intro k H ι _ _ _ _ A
  refine ⟨?_, fun _ _ _ C => compact C, fun _ _ _ => ⟨toD, toC, uniq⟩,
    fun _ _ _ _ _ _ => hom, ?_⟩
  · intro V _ _ C v
    obtain ⟨l,u,w⟩ := localGen C v
    exact ⟨_,u,⟨l,fun _ h => Submodule.subset_span h, comb l⟩,w⟩
  intro V _ _ d lo hi _ _
  constructor
  · intro C h
    choose D e using fun n => toD (C n)
    exact ⟨D, fun n => e n, fun n => (hom _ _ _ _ (e n) (e (n+1)) (d n)).mp (h n),
      forall_congr' (fun n => compact (C n))⟩
  · intro D h
    choose C e using fun n => toC (D n)
    exact ⟨C, fun n => e n, fun n => (hom _ _ _ _ (fun x => (e n x).symm)
      (fun x => (e (n+1) x).symm) (d n)).mpr (h n),
      forall_congr' (fun n => compact (C n))⟩
