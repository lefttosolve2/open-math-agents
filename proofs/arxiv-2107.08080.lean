import OMAStatements.S_arxiv_2107_08080

-- Whole root. Own degree-descending slice regularization and saturation argument.
-- Source: Kazhdan--Polishchuk, MRL30(1)(2023)143--166, DOI10.4310/MRL.2023.v30.n1.a7.
-- Background: Ananyan--Hochster, JAMS33(2020)291--309, DOI10.1090/jams/932.

namespace E142.HypersurfaceSaturation
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

set_option maxHeartbeats 2000000 in
def codim (L : Submodule K V) : ℕ := finrank K V-finrank K L

set_option maxHeartbeats 2000000 in
def Vanishes (f : V → K) (L : Submodule K V) : Prop := ∀ x∈L,f x=0

set_option maxHeartbeats 2000000 in
def Minimizers (f : V → K) (r : ℕ) : Set (Submodule K V) :=
  {L | L≠⊥ ∧ Vanishes f L ∧ codim L=r}

set_option maxHeartbeats 2000000 in
theorem codim_antitone {L M : Submodule K V} (h : L≤M) : codim M≤codim L := by
  have hdim := Submodule.finrank_mono h
  unfold codim
  omega

set_option maxHeartbeats 2000000 in
theorem eq_of_le_of_codim_le {L M : Submodule K V} (h : L≤M)
    (hc : codim L≤codim M) : L=M := by
  apply Submodule.eq_of_le_of_finrank_le h
  have hl := L.finrank_le
  have hm := M.finrank_le
  unfold codim at hc
  omega

set_option maxHeartbeats 2000000 in
theorem minimal_saturation_eq (f : V→K) (r : ℕ) (L A : Submodule K V)
    (hmin : IsLeast {c : ℕ | (Minimizers f c).Nonempty} r)
    (hL : L∈Minimizers f r) (hsat : Vanishes f (L⊔A)) : L⊔A=L := by
  apply (eq_of_le_of_codim_le (show L≤L⊔A from le_sup_left) ?_).symm
  have hne : L⊔A≠⊥ := by
    intro h
    exact hL.1 (le_bot_iff.mp (h ▸ (show L≤L⊔A from le_sup_left)))
  have hM : (Minimizers f (codim (L⊔A))).Nonempty :=
    ⟨L⊔A,hne,hsat,rfl⟩
  have h := hmin.2 hM
  simpa only [hL.2.2] using h

set_option maxHeartbeats 2000000 in
theorem common_core (f : V→K) (r : ℕ) (A : Submodule K V)
    (hmin : IsLeast {c : ℕ | (Minimizers f c).Nonempty} r)
    (hsat : ∀ L∈Minimizers f r,Vanishes f (L⊔A)) :
    A ≤ sInf (Minimizers f r) := by
  apply le_sInf
  intro L hL
  have h := minimal_saturation_eq f r L A hmin hL (hsat L hL)
  exact h ▸ (show A≤L⊔A from le_sup_right)

set_option maxHeartbeats 2000000 in
theorem whole_codimension_bridge (f : V→K) (r C : ℕ) (A : Submodule K V)
    (hmin : IsLeast {c : ℕ | (Minimizers f c).Nonempty} r)
    (hsat : ∀ L∈Minimizers f r,Vanishes f (L⊔A))
    (hbound : codim A≤C) : codim (sInf (Minimizers f r))≤C :=
  (codim_antitone (common_core f r A hmin hsat)).trans hbound

end
end E142.HypersurfaceSaturation

namespace E142.HypersurfaceBudget3
noncomputable section

-- Degree-zero residuals are kept. A bad combination in degree zero is
-- the zero constant, so eliminating it introduces no new residual forms.
set_option maxHeartbeats 2000000 in
def children (j T : ℕ) : Multiset ℕ :=
  if j=0 then 0 else Multiset.replicate T (j-1)

set_option maxHeartbeats 2000000 in
def next (M : Multiset ℕ) (j T : ℕ) : Multiset ℕ :=
  M.erase j + children j T

set_option maxHeartbeats 2000000 in
theorem next_lt (M : Multiset ℕ) (j T : ℕ) (hj : j∈M) :
    Multiset.IsDershowitzMannaLT (next M j T) M := by
  refine ⟨M.erase j,children j T,{j},by simp,rfl,?_,?_⟩
  · exact (Multiset.add_singleton_eq_iff.mpr ⟨hj,rfl⟩).symm
  · intro y hy
    refine ⟨j,by simp,?_⟩
    unfold children at hy
    split_ifs at hy with he
    · simp at hy
    · have heq : y=j-1 := (Multiset.mem_replicate.mp hy).2
      omega

set_option maxHeartbeats 2000000 in
def budget (r : ℕ) : Multiset ℕ → ℕ → ℕ :=
  Multiset.wellFounded_isDershowitzMannaLT.fix fun M rec w =>
    max w (M.toFinset.attach.sup fun j =>
      (Finset.range (r+w+1)).sup fun t =>
        rec (next M j.val t)
          (next_lt M j.val t (Multiset.mem_toFinset.mp j.property)) (w+(r+w)))

set_option maxHeartbeats 2000000 in
theorem budget_eq (r : ℕ) (M : Multiset ℕ) (w : ℕ) :
    budget r M w = max w (M.toFinset.attach.sup fun j =>
      (Finset.range (r+w+1)).sup fun t =>
        budget r (next M j.val t) (w+(r+w))) := by
  conv_lhs => rw [budget,WellFounded.fix_eq]
  rfl

set_option maxHeartbeats 2000000 in
theorem weight_le (r : ℕ) (M : Multiset ℕ) (w : ℕ) : w≤budget r M w := by
  rw [budget_eq]
  exact le_max_left _ _

set_option maxHeartbeats 2000000 in
theorem child_budget_le (r : ℕ) (M : Multiset ℕ) (w j t : ℕ)
    (hj : j∈M) (ht : t≤r+w) :
    budget r (next M j t) (w+(r+w)) ≤ budget r M w := by
  rw [budget_eq r M w]
  apply le_trans ?_ (le_max_right _ _)
  let x : {j // j∈M.toFinset} := ⟨j,Multiset.mem_toFinset.mpr hj⟩
  have h1 := Finset.le_sup (s:=Finset.range (r+w+1))
    (f:=fun t => budget r (next M j t) (w+(r+w)))
    (Finset.mem_range.mpr (by omega : t<r+w+1))
  have h2 := Finset.le_sup (s:=M.toFinset.attach)
    (f:=fun x => (Finset.range (r+w+1)).sup fun t =>
      budget r (next M x.val t) (w+(r+w)))
    (Finset.mem_attach M.toFinset x)
  exact h1.trans h2

-- A budget for the initial one-form expression. It is not evaluated:
-- only the two monotone edge inequalities above are used in the proof.
set_option maxHeartbeats 2000000 in
def rootBound (r d : ℕ) : ℕ := budget r {d} 0

end
end E142.HypersurfaceBudget3

namespace E142.HypersurfaceLine
open scoped BigOperators
noncomputable section
variable {K σ : Type*} [Field K]

set_option maxHeartbeats 2000000 in
def Top (j : ℕ) (p : Polynomial K) (c : K) : Prop :=
  p.natDegree≤j ∧ p.coeff j=c

set_option maxHeartbeats 2000000 in
theorem top_zero (j : ℕ) : Top j (0 : Polynomial K) 0 := by
  simp [Top]

set_option maxHeartbeats 2000000 in
theorem top_C (c : K) : Top 0 (Polynomial.C c) c := by
  simp [Top]

set_option maxHeartbeats 2000000 in
theorem top_add {j : ℕ} {p q : Polynomial K} {a b : K}
    (hp : Top j p a) (hq : Top j q b) : Top j (p+q) (a+b) := by
  refine ⟨Polynomial.natDegree_add_le_of_degree_le hp.1 hq.1,?_⟩
  simp only [Polynomial.coeff_add,hp.2,hq.2]

set_option maxHeartbeats 2000000 in
theorem top_mul {j k : ℕ} {p q : Polynomial K} {a b : K}
    (hp : Top j p a) (hq : Top k q b) : Top (j+k) (p*q) (a*b) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp.1 hq.1),?_⟩
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp.1 hq.1,hp.2,hq.2]

set_option maxHeartbeats 2000000 in
theorem top_pow {j : ℕ} {p : Polynomial K} {a : K}
    (hp : Top j p a) (k : ℕ) : Top (j*k) (p^k) (a^k) := by
  induction k with
  | zero => simpa using top_C (1 : K)
  | succ k ih => simpa only [Nat.mul_succ,pow_succ] using top_mul ih hp

set_option maxHeartbeats 2000000 in
theorem top_prod {ι : Type*} (s : Finset ι) (p : ι→Polynomial K) (j : ι→ℕ)
    (a : ι→K) (h : ∀ i∈s,Top (j i) (p i) (a i)) :
    Top (∑ i∈s,j i) (∏ i∈s,p i) (∏ i∈s,a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using top_C (1 : K)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact top_mul (h i (by simp)) (ih (fun k hk=>h k (by simp [hk])))

set_option maxHeartbeats 2000000 in
theorem top_coordinate (a b : K) :
    Top 1 (Polynomial.C a+Polynomial.C b*Polynomial.X) b := by
  constructor
  · apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  · simp

set_option maxHeartbeats 2000000 in
def line (v z : σ→K) : MvPolynomial σ K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i=>Polynomial.C (v i)+Polynomial.C (z i)*Polynomial.X)

set_option maxHeartbeats 2000000 in
theorem line_eval (q : MvPolynomial σ K) (v z : σ→K) (t : K) :
    (line v z q).eval t=MvPolynomial.eval (v+t•z) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [line]
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,Polynomial.eval_mul,hp,MvPolynomial.eval_X]
    congr 1
    simp only [line,MvPolynomial.eval₂Hom_X',Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

set_option maxHeartbeats 2000000 in
theorem top_monomial (m : σ→₀ℕ) (c : K) (v z : σ→K) :
    Top m.degree (line v z (MvPolynomial.monomial m c))
      (MvPolynomial.eval z (MvPolynomial.monomial m c)) := by
  classical
  have h := top_prod m.support
    (fun i=>(Polynomial.C (v i)+Polynomial.C (z i)*Polynomial.X)^(m i))
    (fun i=>m i) (fun i=>(z i)^(m i))
    (fun i _=>by simpa using top_pow (top_coordinate (v i) (z i)) (m i))
  have hc := top_mul (top_C c) h
  simpa [line,MvPolynomial.eval₂_monomial,MvPolynomial.eval_monomial,
    Finsupp.prod,Finsupp.degree_apply] using hc

set_option maxHeartbeats 2000000 in
theorem homogeneous_top (q : MvPolynomial σ K) (j : ℕ)
    (hq : q.IsHomogeneous j) (v z : σ→K) :
    Top j (line v z q) (MvPolynomial.eval z q) := by
  induction hq using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa using top_zero (K:=K) j
  | add p q hp hq ihp ihq =>
    simpa only [map_add] using top_add ihp ihq
  | monomial m c hm =>
    have hd : m.degree=j := by simpa only [Finsupp.degree_eq_weight_one,Pi.one_def] using hm
    simpa only [hd] using top_monomial m c v z

end
end E142.HypersurfaceLine

namespace E142.HypersurfaceAlgebra
open scoped BigOperators
open Module MvPolynomial
noncomputable section
variable {K σ : Type*} [Field K] [Fintype σ]

set_option maxHeartbeats 2000000 in
def linearPoly : Module.Dual K (σ→K) →ₗ[K] MvPolynomial σ K := by
  classical
  exact {
    toFun := fun l=>∑ i,(l (Pi.single i 1)) • MvPolynomial.X i
    map_add' := by intro l m; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intro c l; simp [Finset.smul_sum,smul_smul] }

set_option maxHeartbeats 2000000 in
theorem linearPoly_eval (l : Module.Dual K (σ→K)) (v : σ→K) :
    MvPolynomial.eval v (linearPoly l)=l v := by
  classical
  have hv : (∑ i,(v i) • Pi.single i (1 : K))=v := by ext i; simp [Pi.single_apply]
  have h := congrArg l hv
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simpa [linearPoly,Algebra.smul_def,MvPolynomial.algebraMap_eq,mul_comm] using h

set_option maxHeartbeats 2000000 in
theorem linearPoly_homogeneous (l : Module.Dual K (σ→K)) :
    (linearPoly l).IsHomogeneous 1 := by
  classical
  apply (MvPolynomial.homogeneousSubmodule σ K 1).sum_mem
  intro i _
  exact (MvPolynomial.homogeneousSubmodule σ K 1).smul_mem _
    (MvPolynomial.isHomogeneous_X K i)

variable [Infinite K]

set_option maxHeartbeats 2000000 in
theorem linearPoly_proj (i : σ) :
    linearPoly (LinearMap.proj i : (σ→K)→ₗ[K] K)=MvPolynomial.X i := by
  apply MvPolynomial.funext
  intro v
  simp [linearPoly_eval]

set_option maxHeartbeats 2000000 in
def pull (A : (σ→K)→ₗ[K] (σ→K)) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.aeval fun i=>linearPoly ((LinearMap.proj i).comp A)

set_option maxHeartbeats 2000000 in
theorem pull_X (A : (σ→K)→ₗ[K] (σ→K)) (i : σ) :
    pull A (MvPolynomial.X i)=linearPoly ((LinearMap.proj i).comp A) := by
  simp [pull]


set_option maxHeartbeats 2000000 in
theorem pull_eval (A : (σ→K)→ₗ[K] (σ→K)) (q : MvPolynomial σ K) (v : σ→K) :
    MvPolynomial.eval v (pull A q)=MvPolynomial.eval (A v) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [pull]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,pull_X,linearPoly_eval,MvPolynomial.eval_X]
    rfl

set_option maxHeartbeats 2000000 in
theorem sub_pull_mem (A : (σ→K)→ₗ[K] (σ→K)) (I : Ideal (MvPolynomial σ K))
    (hX : ∀ i,MvPolynomial.X i-pull A (MvPolynomial.X i)∈I)
    (q : MvPolynomial σ K) : q-pull A q∈I := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [pull]
  | add p q hp hq =>
    convert I.add_mem hp hq using 1 <;> simp only [map_add] <;> ring
  | mul_X p i hp =>
    have h1 := I.mul_mem_left (MvPolynomial.X i) hp
    have h2 := I.mul_mem_left (pull A p) (hX i)
    convert I.add_mem h1 h2 using 1 <;> simp only [map_mul] <;> ring

set_option maxHeartbeats 2000000 in
theorem component_mul_linear (p l : MvPolynomial σ K) (j : ℕ)
    (hl : l.IsHomogeneous 1) (hj : 1≤j) :
    MvPolynomial.homogeneousComponent j (p*l)=
      MvPolynomial.homogeneousComponent (j-1) p*l := by
  classical
  have he : p*l=∑ k∈Finset.range (p.totalDegree+1),
      MvPolynomial.homogeneousComponent k p*l := by
    rw [← Finset.sum_mul,MvPolynomial.sum_homogeneousComponent]
  have hterm (k : ℕ) :
      MvPolynomial.homogeneousComponent j (MvPolynomial.homogeneousComponent k p*l)=
        if j=k+1 then MvPolynomial.homogeneousComponent k p*l else 0 :=
    MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous k p).mul hl)
  rw [he,map_sum]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (j-1)]
  · simp [Nat.sub_add_cancel hj]
  · intro k hk hne
    have hkj : j≠k+1 := by omega
    simp [hkj]
  · intro hnot
    have hlt : p.totalDegree<j-1 := by
      simp only [Finset.mem_range,not_lt] at hnot
      omega
    simp [MvPolynomial.homogeneousComponent_eq_zero (j-1) p hlt]

set_option maxHeartbeats 2000000 in
theorem homogeneous_ideal_decomposition (Z : Submodule K (σ→K))
    (q : MvPolynomial σ K) (j : ℕ) (hq : q.IsHomogeneous j) (hj : 0<j)
    (hvan : ∀ v∈Z,MvPolynomial.eval v q=0) :
    ∃ (l : Fin (finrank K Z.dualAnnihilator)→Module.Dual K (σ→K))
      (h : Fin (finrank K Z.dualAnnihilator)→MvPolynomial σ K),
      (∀ i,(h i).IsHomogeneous (j-1)) ∧
      q=∑ i,linearPoly (l i)*h i := by
  classical
  letI : Module.Free K Z.dualAnnihilator := Module.Free.of_divisionRing K Z.dualAnnihilator
  let b := Module.finBasis K Z.dualAnnihilator
  let ls : Fin (finrank K Z.dualAnnihilator)→Module.Dual K (σ→K) := fun i=>b i
  let I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range fun i=>linearPoly (ls i))
  have hall : ∀ l∈Z.dualAnnihilator,linearPoly l∈I := by
    intro l hl
    have he : (∑ i,(b.repr ⟨l,hl⟩ i) • ls i)=l := by
      simpa only [Submodule.coe_sum,Submodule.coe_smul,ls] using
        congrArg Subtype.val (b.sum_repr ⟨l,hl⟩)
    rw [← he,map_sum]
    apply I.sum_mem
    intro i _
    rw [map_smul,Algebra.smul_def,MvPolynomial.algebraMap_eq]
    exact I.mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
  obtain ⟨retract,hret⟩ := Z.subtype.exists_leftInverse_of_injective Z.ker_subtype
  let A : (σ→K)→ₗ[K] (σ→K) := Z.subtype.comp retract
  have hAZ : ∀ v∈Z,A v=v := by
    intro v hv
    have h := LinearMap.congr_fun hret ⟨v,hv⟩
    exact congrArg Subtype.val h
  have hAimage : ∀ v,A v∈Z := fun v=>(retract v).property
  have hX : ∀ i,MvPolynomial.X i-pull A (MvPolynomial.X i)∈I := by
    intro i
    let l : Module.Dual K (σ→K) := LinearMap.proj i-(LinearMap.proj i).comp A
    have hl : l∈Z.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      simp [l,hAZ v hv]
    have h := hall l hl
    simpa only [l,map_sub,linearPoly_proj,pull_X] using h
  have hzero : pull A q=0 := by
    apply MvPolynomial.funext
    intro v
    rw [pull_eval,hvan (A v) (hAimage v),map_zero]
  have hqI : q∈I := by simpa only [hzero,sub_zero] using sub_pull_mem A I hX q
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hqI
  refine ⟨ls,(fun i=>MvPolynomial.homogeneousComponent (j-1) (a i)),
    (fun i=>MvPolynomial.homogeneousComponent_isHomogeneous (j-1) (a i)),?_⟩
  have he := congrArg (MvPolynomial.homogeneousComponent j) ha
  rw [MvPolynomial.homogeneousComponent_eq_self hq,map_sum] at he
  simp_rw [component_mul_linear _ _ j (linearPoly_homogeneous _) (by omega)] at he
  simpa only [mul_comm] using he.symm

end
end E142.HypersurfaceAlgebra

namespace E142.HypersurfaceFamily
open Module
open scoped BigOperators
noncomputable section
open scoped Classical
variable {K σ : Type*} [Field K] [Fintype σ]

set_option maxHeartbeats 2000000 in
theorem sum_sum_fintype {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (F : Fintype (α⊕β)) (f : α⊕β→M) :
    (∑ i∈F.elems,f i)=(∑ i,f (Sum.inl i))+(∑ i,f (Sum.inr i)) := by
  classical
  have he : F.elems=(Finset.univ : Finset α).disjSum (Finset.univ : Finset β) := by
    ext i
    rcases i with i | i <;> simp [F.complete]
  rw [he,Finset.sum_disjSum]

set_option maxHeartbeats 2000000 in
structure Family (σ K : Type*) [Field K] where
  idx : Type
  fintype : Fintype idx
  degree : idx→ℕ
  poly : idx→MvPolynomial σ K
  coefficient : idx→(σ→K)→K

instance indexFintype (E : Family σ K) : Fintype E.idx :=
  E.fintype

set_option maxHeartbeats 2000000 in
def bag (E : Family σ K) : Multiset ℕ := ∑ i,({E.degree i} : Multiset ℕ)

set_option maxHeartbeats 2000000 in
def Homogeneous (E : Family σ K) : Prop := ∀ i,(E.poly i).IsHomogeneous (E.degree i)

set_option maxHeartbeats 2000000 in
def Expresses (E : Family σ K) (f : (σ→K)→K) : Prop :=
  ∀ v,f v=∑ i,E.coefficient i v*MvPolynomial.eval v (E.poly i)

set_option maxHeartbeats 2000000 in
def Invariant (E : Family σ K) (W : Submodule K (Module.Dual K (σ→K))) : Prop :=
  ∀ i v z,z∈W.dualCoannihilator→E.coefficient i (v+z)=E.coefficient i v

set_option maxHeartbeats 2000000 in
def combo (E : Family σ K) (c : E.idx→K) : MvPolynomial σ K :=
  ∑ i,MvPolynomial.C (c i)*E.poly i

set_option maxHeartbeats 2000000 in
def Regular (E : Family σ K) (T : ℕ) : Prop :=
  ∀ j (p : E.idx) (c : E.idx→K), E.degree p=j → c p=1 →
    (∀ i,E.degree i≠j→c i=0) → ∀ Z : Submodule K (σ→K),
      E142.HypersurfaceSaturation.codim Z≤T →
      ¬ (∀ v∈Z,MvPolynomial.eval v (combo E c)=0)

set_option maxHeartbeats 2000000 in
theorem combo_eval (E : Family σ K) (c : E.idx→K) (v : σ→K) :
    MvPolynomial.eval v (combo E c)=∑ i,c i*MvPolynomial.eval v (E.poly i) := by
  simp [combo]

set_option maxHeartbeats 2000000 in
theorem combo_homogeneous (E : Family σ K) (hE : Homogeneous E) (j : ℕ)
    (c : E.idx→K) (hsupp : ∀ i,E.degree i≠j→c i=0) :
    (combo E c).IsHomogeneous j := by
  classical
  unfold combo
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  by_cases hi : E.degree i=j
  · simpa only [hi] using (hE i).C_mul (c i)
  · rw [hsupp i hi,MvPolynomial.C_0,zero_mul]
    exact MvPolynomial.isHomogeneous_zero σ K j

set_option maxHeartbeats 2000000 in
theorem bag_split (E : Family σ K) (p : E.idx) :
    bag E={E.degree p}+∑ i : {i : E.idx // i≠p},({E.degree i.val} : Multiset ℕ) :=
  Fintype.sum_eq_add_sum_subtype_ne _ p

set_option maxHeartbeats 2000000 in
abbrev replace (E : Family σ K) (p : E.idx) (c : E.idx→K) (t : ℕ)
    (l : Fin t→Module.Dual K (σ→K)) (h : Fin t→MvPolynomial σ K) : Family σ K where
  idx := {i : E.idx // i≠p} ⊕ Fin t
  fintype := inferInstance
  degree := Sum.elim (fun i=>E.degree i.val) (fun _=>E.degree p-1)
  poly := Sum.elim (fun i=>E.poly i.val) h
  coefficient := Sum.elim
    (fun i v=>E.coefficient i.val v-E.coefficient p v*c i.val)
    (fun k v=>E.coefficient p v*l k v)

set_option maxHeartbeats 2000000 in
theorem univ_replace (E : Family σ K) (p : E.idx) (c : E.idx→K)
    (t : ℕ) (l : Fin t→Module.Dual K (σ→K)) (h : Fin t→MvPolynomial σ K) :
    (Finset.univ : Finset (replace E p c t l h).idx)=
      (Finset.univ : Finset {i : E.idx // i≠p}).disjSum (Finset.univ : Finset (Fin t)) := by
  classical
  ext i
  rcases i with i | k <;> simp

set_option maxHeartbeats 2000000 in
theorem replace_homogeneous (E : Family σ K) (p : E.idx) (c : E.idx→K)
    (t : ℕ) (l : Fin t→Module.Dual K (σ→K)) (h : Fin t→MvPolynomial σ K)
    (hE : Homogeneous E) (hh : ∀ i,(h i).IsHomogeneous (E.degree p-1)) :
    Homogeneous (replace E p c t l h) := by
  intro i
  rcases i with i | k
  · exact hE i.val
  · exact hh k

set_option maxHeartbeats 2000000 in
theorem replace_bag (E : Family σ K) (p : E.idx) (c : E.idx→K)
    (t : ℕ) (l : Fin t→Module.Dual K (σ→K)) (h : Fin t→MvPolynomial σ K) :
    bag (replace E p c t l h)=
      (bag E).erase (E.degree p)+Multiset.replicate t (E.degree p-1) := by
  classical
  rw [bag_split E p,Multiset.singleton_add,Multiset.erase_cons_head]
  unfold bag
  rw [univ_replace E p c t l h,Finset.sum_disjSum]
  simp only [replace,
    Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Multiset.nsmul_singleton]

set_option maxHeartbeats 2000000 in
theorem sum_eliminate {ι : Type*} [Fintype ι] (p : ι) (a c b : ι→K)
    (t : ℕ) (l h : Fin t→K) (hcp : c p=1)
    (hcombo : ∑ i,c i*b i=∑ k,l k*h k) :
    ∑ i,a i*b i=
      (∑ i : {i : ι // i≠p},(a i.val-a p*c i.val)*b i.val)+
      ∑ k,(a p*l k)*h k := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ p] at hcombo ⊢
  simp only [hcp,one_mul] at hcombo
  simp_rw [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  rw [← hcombo]
  ring

set_option maxHeartbeats 2000000 in
theorem replace_expresses (E : Family σ K) (p : E.idx) (c : E.idx→K)
    (t : ℕ) (l : Fin t→Module.Dual K (σ→K)) (h : Fin t→MvPolynomial σ K)
    (f : (σ→K)→K) (hE : Expresses E f) (hcp : c p=1)
    (hcombo : combo E c=∑ k,E142.HypersurfaceAlgebra.linearPoly (l k)*h k) :
    Expresses (replace E p c t l h) f := by
  intro v
  rw [univ_replace E p c t l h,Finset.sum_disjSum]
  have hc := congrArg (MvPolynomial.eval v) hcombo
  simp only [combo_eval,map_sum,map_mul,E142.HypersurfaceAlgebra.linearPoly_eval] at hc
  rw [hE v]
  have he := sum_eliminate p (fun i=>E.coefficient i v) c
    (fun i=>MvPolynomial.eval v (E.poly i)) t (fun k=>l k v)
    (fun k=>MvPolynomial.eval v (h k)) hcp hc
  simpa only [replace,
    Sum.elim_inl,Sum.elim_inr] using he

set_option maxHeartbeats 2000000 in
theorem invariant_mono (E : Family σ K) {W U : Submodule K (Module.Dual K (σ→K))}
    (hWU : W≤U) (hE : Invariant E W) : Invariant E U := by
  intro i v z hz
  apply hE i v z
  rw [Submodule.mem_dualCoannihilator] at hz ⊢
  intro l hl
  exact hz l (hWU hl)

set_option maxHeartbeats 2000000 in
theorem replace_invariant (E : Family σ K) (p : E.idx) (c : E.idx→K)
    (t : ℕ) (l : Fin t→Module.Dual K (σ→K)) (h : Fin t→MvPolynomial σ K)
    (W : Submodule K (Module.Dual K (σ→K))) (hE : Invariant E W) :
    Invariant (replace E p c t l h) (W⊔Submodule.span K (Set.range l)) := by
  have hmono := invariant_mono E (show W≤W⊔Submodule.span K (Set.range l) from le_sup_left) hE
  intro i v z hz
  rcases i with i | k
  · dsimp [replace]
    rw [hmono i.val v z hz,hmono p v z hz]
  · dsimp [replace]
    rw [hmono p v z hz,map_add]
    have hlz : l k z=0 := by
      rw [Submodule.mem_dualCoannihilator] at hz
      have hle : Submodule.span K (Set.range l)≤W⊔Submodule.span K (Set.range l) := le_sup_right
      exact hz (l k) (hle (Submodule.subset_span ⟨k,rfl⟩))
    rw [hlz,add_zero]

end
end E142.HypersurfaceFamily

namespace E142.HypersurfaceSeparation
open Module E142.HypersurfaceFamily E142.HypersurfaceSaturation
open scoped BigOperators
noncomputable section
variable {K σ : Type*} [Field K] [Fintype σ] [Infinite K]

set_option maxHeartbeats 2000000 in
theorem codim_inf_le (L A : Submodule K (σ→K)) :
    codim (L⊓A)≤codim L+codim A := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq L A
  have hsup := (L⊔A).finrank_le
  have hL := L.finrank_le
  have hA := A.finrank_le
  have hi := (L⊓A).finrank_le
  unfold codim
  omega

set_option maxHeartbeats 2000000 in
theorem codim_annihilator (W : Submodule K (Module.Dual K (σ→K))) :
    codim W.dualCoannihilator=finrank K W := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  unfold codim
  omega

set_option maxHeartbeats 2000000 in
theorem coefficients_zero (E : Family σ K) (hE : Homogeneous E)
    (Z : Submodule K (σ→K)) (T : ℕ) (hZ : codim Z≤T) (hreg : Regular E T)
    (v : σ→K) (a : E.idx→K)
    (hvan : ∀ z∈Z,∑ i,a i*MvPolynomial.eval (v+z) (E.poly i)=0) :
    ∀ i,a i=0 := by
  classical
  by_contra hall
  push Not at hall
  let s : Finset E.idx := Finset.univ.filter fun i=>a i≠0
  have hs : s.Nonempty := by obtain ⟨i,hi⟩:=hall; exact ⟨i,by simp [s,hi]⟩
  obtain ⟨p,hp,hmax⟩ := s.exists_max_image E.degree hs
  have hap : a p≠0 := (Finset.mem_filter.mp hp).2
  let j := E.degree p
  let c : E.idx→K := fun i=>if E.degree i=j then a i/a p else 0
  have hcp : c p=1 := by simp [c,j,hap]
  have hcsupp : ∀ i,E.degree i≠j→c i=0 := by intro i hi; simp [c,hi]
  apply hreg j p c rfl hcp hcsupp Z hZ
  intro z hz
  let P : Polynomial K := ∑ i,Polynomial.C (a i)*E142.HypersurfaceLine.line v z (E.poly i)
  have hP : P=0 := by
    apply Polynomial.funext
    intro t
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      E142.HypersurfaceLine.line_eval,Polynomial.eval_zero]
    exact hvan (t•z) (Z.smul_mem t hz)
  have hcoef := congrArg (fun p : Polynomial K=>p.coeff j) hP
  simp only [P,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_zero] at hcoef
  rw [combo_eval]
  calc
    ∑ i,c i*MvPolynomial.eval z (E.poly i)=
        (∑ i,a i*(E142.HypersurfaceLine.line v z (E.poly i)).coeff j)/a p := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      have htop := E142.HypersurfaceLine.homogeneous_top (E.poly i) (E.degree i) (hE i) v z
      by_cases hij : E.degree i=j
      · simp only [c,if_pos hij,← hij,htop.2,ite_true]
        ring
      · simp only [c,if_neg hij,zero_mul]
        by_cases hai : a i=0
        · simp [hai]
        · have hmem : i∈s := by simp [s,hai]
          have hle := hmax i hmem
          have hlt : E.degree i<j := by dsimp [j] at *; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (htop.1.trans_lt hlt)]
          simp
    _=0 := by rw [hcoef,zero_div]

set_option maxHeartbeats 2000000 in
theorem expression_saturates (E : Family σ K) (W : Submodule K (Module.Dual K (σ→K)))
    (f : (σ→K)→K) (L : Submodule K (σ→K)) (T : ℕ)
    (hE : Homogeneous E) (hexpr : Expresses E f) (hinv : Invariant E W)
    (hreg : Regular E T) (hvan : Vanishes f L)
    (hcodim : codim (L⊓W.dualCoannihilator)≤T) :
    Vanishes f (L⊔W.dualCoannihilator) := by
  intro x hx
  obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have hc : ∀ i,E.coefficient i v=0 := by
    apply coefficients_zero E hE (L⊓W.dualCoannihilator) T hcodim hreg v
      (fun i=>E.coefficient i v)
    intro u hu
    have hzero := hvan (v+u) (L.add_mem hv hu.1)
    rw [hexpr (v+u)] at hzero
    convert hzero using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hinv i v u hu.2]
  rw [hexpr (v+z)]
  apply Finset.sum_eq_zero
  intro i _
  rw [hinv i v z hz,hc i,zero_mul]

end
end E142.HypersurfaceSeparation

namespace E142.HypersurfaceRegularization
open Module E142.HypersurfaceFamily E142.HypersurfaceSaturation
open scoped BigOperators
noncomputable section
variable {K σ : Type*} [Field K] [Fintype σ] [Infinite K]

set_option maxHeartbeats 2000000 in
theorem bounded_decomposition (q : MvPolynomial σ K) (j : ℕ) (hq : q.IsHomogeneous j)
    (Z : Submodule K (σ→K)) (T : ℕ) (hZ : codim Z≤T)
    (hvan : ∀ v∈Z,MvPolynomial.eval v q=0) :
    ∃ t : ℕ, t≤T ∧ ∃ (l : Fin t→Module.Dual K (σ→K))
      (h : Fin t→MvPolynomial σ K),
      (j=0→t=0) ∧ (∀ i,(h i).IsHomogeneous (j-1)) ∧
      q=∑ i,E142.HypersurfaceAlgebra.linearPoly (l i)*h i := by
  classical
  by_cases hj : j=0
  · subst j
    have he : q=MvPolynomial.C (q.coeff 0) := by
      calc
        q=MvPolynomial.homogeneousComponent 0 q := (MvPolynomial.homogeneousComponent_eq_self hq).symm
        _=MvPolynomial.C (q.coeff 0) := MvPolynomial.homogeneousComponent_zero q
    have hqzero : q=0 := by
      have hz := hvan 0 Z.zero_mem
      rw [he] at hz ⊢
      have hc : q.coeff 0=0 := by simpa using hz
      simp only [hc,MvPolynomial.C_0]
    refine ⟨0,Nat.zero_le _,(fun i=>Fin.elim0 i),(fun i=>Fin.elim0 i),
      (fun _=>rfl),(fun i=>Fin.elim0 i),?_⟩
    simp [hqzero]
  · obtain ⟨l,h,hh,he⟩ :=
      E142.HypersurfaceAlgebra.homogeneous_ideal_decomposition Z q j hq (by omega) hvan
    have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
    have ht : finrank K Z.dualAnnihilator≤T := by unfold codim at hZ; omega
    exact ⟨finrank K Z.dualAnnihilator,ht,l,h,(fun he=>False.elim (hj he)),hh,he⟩

set_option maxHeartbeats 2000000 in
theorem span_family_finrank_le (t : ℕ) (l : Fin t→Module.Dual K (σ→K)) :
    finrank K (Submodule.span K (Set.range l))≤t := by
  classical
  calc
    finrank K (Submodule.span K (Set.range l))≤(Set.range l).toFinset.card :=
      finrank_span_le_card _
    _=Fintype.card (Set.range l) := Set.toFinset_card _
    _≤Fintype.card (Fin t) := Fintype.card_range_le l
    _=t := Fintype.card_fin t

set_option maxHeartbeats 2000000 in
theorem enlarged_finrank_le (W : Submodule K (Module.Dual K (σ→K))) (w T t : ℕ)
    (l : Fin t→Module.Dual K (σ→K)) (hW : finrank K W≤w) (ht : t≤T) :
    finrank K (W⊔Submodule.span K (Set.range l) : Submodule K (Module.Dual K (σ→K)))≤w+T := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K (Set.range l))
  have hs := span_family_finrank_le t l
  omega

set_option maxHeartbeats 2000000 in
theorem regularize (r : ℕ) (M : Multiset ℕ) (w : ℕ) (E : Family σ K)
    (W : Submodule K (Module.Dual K (σ→K))) (f : (σ→K)→K)
    (hbag : bag E=M) (hW : finrank K W≤w) (hHom : Homogeneous E)
    (hInv : Invariant E W) (hExpr : Expresses E f) :
    ∃ (E' : Family σ K) (W' : Submodule K (Module.Dual K (σ→K))) (w' : ℕ),
      Homogeneous E' ∧ Expresses E' f ∧ Invariant E' W' ∧
      Regular E' (r+w') ∧ finrank K W'≤w' ∧
      w'≤E142.HypersurfaceBudget3.budget r M w := by
  classical
  have hwf : WellFounded (Multiset.IsDershowitzMannaLT : Multiset ℕ→Multiset ℕ→Prop) :=
    Multiset.wellFounded_isDershowitzMannaLT
  induction M using hwf.induction generalizing w E W f with
  | h M ih =>
    by_cases hgood : Regular E (r+w)
    · exact ⟨E,W,w,hHom,hExpr,hInv,hgood,hW,E142.HypersurfaceBudget3.weight_le r M w⟩
    · unfold Regular at hgood
      push Not at hgood
      obtain ⟨j,p,c,hpj,hcp,hsupp,Z,hZ,hvan⟩ := hgood
      have hq := combo_homogeneous E hHom j c hsupp
      obtain ⟨t,ht,l,h,htzero,hh,hcombo⟩ :=
        bounded_decomposition (combo E c) j hq Z (r+w) hZ hvan
      let Enew := replace E p c t l h
      let Wnew := W⊔Submodule.span K (Set.range l)
      have hnewHom : Homogeneous Enew :=
        replace_homogeneous E p c t l h hHom (by simpa only [hpj] using hh)
      have hnewInv : Invariant Enew Wnew := replace_invariant E p c t l h W hInv
      have hnewExpr : Expresses Enew f := replace_expresses E p c t l h f hExpr hcp hcombo
      have hnewW : finrank K Wnew≤w+(r+w) := enlarged_finrank_le W w (r+w) t l hW ht
      have hjM : j∈M := by rw [← hbag,bag_split E p]; simp [hpj]
      have hnewBag : bag Enew=E142.HypersurfaceBudget3.next M j t := by
        rw [replace_bag,hbag,hpj]
        unfold E142.HypersurfaceBudget3.next E142.HypersurfaceBudget3.children
        by_cases hj : j=0
        · rw [hj,htzero hj]
          simp
        · simp [hj]
      obtain ⟨E',W',w',hHom',hExpr',hInv',hReg',hW',hB'⟩ :=
        ih (E142.HypersurfaceBudget3.next M j t)
          (E142.HypersurfaceBudget3.next_lt M j t hjM)
          (w+(r+w)) Enew Wnew f hnewBag hnewW hnewHom hnewInv hnewExpr
      exact ⟨E',W',w',hHom',hExpr',hInv',hReg',hW',
        hB'.trans (E142.HypersurfaceBudget3.child_budget_le r M w j t hjM ht)⟩
end
end E142.HypersurfaceRegularization

namespace E142.HypersurfaceWhole
open Module E142.HypersurfaceFamily E142.HypersurfaceSaturation
  E142.HypersurfaceSeparation
open scoped BigOperators
noncomputable section
variable {K σ : Type*} [Field K] [Fintype σ] [Infinite K]

set_option maxHeartbeats 2000000 in
theorem generic_root (q : MvPolynomial σ K) (d r : ℕ) (hq : q.IsHomogeneous d)
    (hmin : IsLeast {c : ℕ | (Minimizers (fun v=>MvPolynomial.eval v q) c).Nonempty} r) :
    codim (sInf (Minimizers (fun v=>MvPolynomial.eval v q) r))≤
      E142.HypersurfaceBudget3.rootBound r d := by
  classical
  let E : Family σ K := {
    idx := Unit
    fintype := inferInstance
    degree := fun _=>d
    poly := fun _=>q
    coefficient := fun _ _=>1 }
  have hbag : bag E={d} := by simp [bag,E]
  have hHom : Homogeneous E := fun _=>hq
  have hInv : Invariant E (⊥ : Submodule K (Module.Dual K (σ→K))) := by
    intro i v z hz
    rfl
  have hExpr : Expresses E (fun v=>MvPolynomial.eval v q) := by
    intro v
    simp [E]
  obtain ⟨E',W',w',hHom',hExpr',hInv',hReg',hW',hB'⟩ :=
    E142.HypersurfaceRegularization.regularize r {d} 0 E ⊥
      (fun v=>MvPolynomial.eval v q) hbag (by simp) hHom hInv hExpr
  apply whole_codimension_bridge (fun v=>MvPolynomial.eval v q) r
    (E142.HypersurfaceBudget3.rootBound r d) W'.dualCoannihilator hmin
  · intro L hL
    apply expression_saturates E' W' (fun v=>MvPolynomial.eval v q) L (r+w')
      hHom' hExpr' hInv' hReg' hL.2.1
    calc
      codim (L⊓W'.dualCoannihilator)≤codim L+codim W'.dualCoannihilator :=
        codim_inf_le _ _
      _=r+finrank K W' := by rw [hL.2.2,codim_annihilator]
      _≤r+w' := Nat.add_le_add_left hW' r
  · rw [codim_annihilator]
    exact hW'.trans hB'

end
end E142.HypersurfaceWhole

namespace E142.HypersurfaceRegistered
open OMA.S_arxiv_2107_08080

set_option maxHeartbeats 2000000 in
theorem solution :
    ∃ C : ℕ→ℕ→ℕ, ∀ (k : Type) [Field k] [PerfectField k] (N d r : ℕ)
      (f : MvPolynomial (Fin (N+1)) k),
      f≠0 → f.IsHomogeneous d → 1≤d →
      IsLeast {c : ℕ | (Subspaces f c).Nonempty} r →
      pcodim (sInf (Subspaces f r))≤C r d := by
  refine ⟨E142.HypersurfaceBudget3.rootBound,?_⟩
  intro k _ _ N d r f hf hhom hd hmin
  let q := MvPolynomial.map (algebraMap k (K k)) f
  have hq : q.IsHomogeneous d := hhom.map _
  have hdim : Module.finrank (K k) (Fin (N+1)→K k)=N+1 := by simp
  have heq (c : ℕ) :
      E142.HypersurfaceSaturation.Minimizers (fun v=>MvPolynomial.eval v q) c=Subspaces f c := by
    ext L
    simp only [E142.HypersurfaceSaturation.Minimizers,Subspaces,Set.mem_ofPred_eq,
      E142.HypersurfaceSaturation.Vanishes,Contained,E142.HypersurfaceSaturation.codim,
      pcodim,hdim,q]
  have hmin' : IsLeast {c : ℕ |
      (E142.HypersurfaceSaturation.Minimizers (fun v=>MvPolynomial.eval v q) c).Nonempty} r := by
    simpa only [heq] using hmin
  have h := E142.HypersurfaceWhole.generic_root q d r hq hmin'
  rw [heq] at h
  simpa only [E142.HypersurfaceSaturation.codim,hdim,pcodim] using h

end E142.HypersurfaceRegistered

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08080.main :=
  E142.HypersurfaceRegistered.solution
