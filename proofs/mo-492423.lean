import OMAStatements.S_mo_492423
import Mathlib

/-!
We use finite measurable partitions throughout. The supremum definition of the
integral gives a tail estimate uniform over all bounded simple minorants. Clip
and round each observation on a common interval grid. Independence factors the
mixed moments and gives a variance bound linear in the sample size for the
centered sum. Another finite grid dominates the error on the deviation event.
Its cutoff may depend on the sample size, while its expectation is controlled
by the same marginal tail estimate.
-/

noncomputable section
namespace OMA.FiniteLaw
open S_mo_492423 Set Filter
open scoped BigOperators Topology

variable {Ω : Type*} (P : FinAddProb Ω)

private theorem full_mem : (univ : Set Ω) ∈ P.𝒜 := by simpa using P.compl_mem P.empty_mem

private theorem meet_mem {A B : Set Ω} (hA : A ∈ P.𝒜) (hB : B ∈ P.𝒜) :
    A ∩ B ∈ P.𝒜 := by simpa using P.compl_mem (P.union_mem (P.compl_mem hA) (P.compl_mem hB))

/-- An arbitrary finite disjoint union has the sum of its cell probabilities. -/
private theorem union_sum {ι : Type*} (s : Finset ι) (A : ι → Set Ω)
    (hm : ∀ i ∈ s, A i ∈ P.𝒜)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    (⋃ i ∈ s, A i) ∈ P.𝒜 ∧ P.prob (⋃ i ∈ s, A i) = ∑ i ∈ s, P.prob (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.empty_mem,P.prob_empty]
  | @insert i s hi ih =>
    have hsub : ∀ j ∈ s, A j ∈ P.𝒜 := fun j hj => hm j (Finset.mem_insert_of_mem hj)
    obtain ⟨hS,hsum⟩ := ih hsub (fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    have hI := hm i (Finset.mem_insert_self _ _)
    have disj : Disjoint (A i) (⋃ j ∈ s, A j) := by
      apply disjoint_left.mpr
      intro x hx hU
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hU
      exact disjoint_left.mp (hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj))) hx hxj
    simp only [Finset.set_biUnion_insert,Finset.sum_insert hi]
    exact ⟨P.union_mem hI hS,(P.prob_union hI hS disj).trans (by rw [hsum])⟩

private theorem partition {ι : Type*} [Fintype ι] (tag : Ω → ι)
    (hm : ∀ i, tag ⁻¹' {i} ∈ P.𝒜) {A : Set Ω} (hA : A ∈ P.𝒜) :
    P.prob A = ∑ i, P.prob (A ∩ tag ⁻¹' {i}) := by
  classical
  let cell (i : ι) := A ∩ tag ⁻¹' {i}
  have disj (i j : ι) (hne : i ≠ j) : Disjoint (cell i) (cell j) :=
    disjoint_left.mpr (fun x hi hj => hne ((show tag x = i from hi.2).symm.trans hj.2))
  have all : (⋃ i ∈ (Finset.univ : Finset ι), cell i) = A := by
    ext x
    exact ⟨fun h => by obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h; exact hi.1,
      fun h => mem_iUnion₂.mpr ⟨tag x,Finset.mem_univ _,h,rfl⟩⟩
  have h := (union_sum P Finset.univ cell (fun i _ => meet_mem P hA (hm i))
    (fun i _ j _ => disj i j)).2
  simpa only [all] using h

private theorem fibers_total {ι : Type*} [Fintype ι] (tag : Ω → ι)
    (hm : ∀ i, tag ⁻¹' {i} ∈ P.𝒜) : ∑ i, P.prob (tag ⁻¹' {i}) = 1 := by
  simpa [P.prob_univ] using (partition P tag hm (full_mem P)).symm

private theorem finite_meet {ι : Type*} (s : Finset ι) (A : ι → Set Ω) (hm : ∀ i ∈ s, A i ∈ P.𝒜) :
    (⋂ i ∈ s, A i) ∈ P.𝒜 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using full_mem P
  | insert i s _ ih =>
    simp only [Finset.set_biInter_insert]
    exact meet_mem P (hm i (Finset.mem_insert_self _ _))
      (ih fun j hj => hm j (Finset.mem_insert_of_mem hj))

open Classical in
private theorem combined_fibers {ι : Type*} [Fintype ι] (A : ι → Set Ω) (hA : ∀ i, A i ∈ P.𝒜)
    (b : ι → Bool) : (fun ω i => decide (ω ∈ A i)) ⁻¹' {b} ∈ P.𝒜 := by
  classical
  let cell (i : ι) := if b i = true then A i else (A i)ᶜ
  have eqn : (fun ω i => decide (ω ∈ A i)) ⁻¹' {b} = ⋂ i ∈ (Finset.univ : Finset ι), cell i := by
    ext ω
    simp only [mem_preimage,mem_singleton_iff,funext_iff,mem_iInter,Finset.mem_univ,true_implies]
    apply forall_congr'
    intro i
    cases h : b i <;> simp [cell,h]
  rw [eqn]
  exact finite_meet P _ _ (fun i _ => by unfold cell; split <;> first | exact hA i | exact P.compl_mem (hA i))

/-- Compute the given simple integral on any finite measurable partition
that decides each of the sets in its representation. -/
private theorem simple_on_partition (s : SimpleFun P.𝒜) {ι : Type*} [Fintype ι]
    (tag : Ω → ι) (hm : ∀ j, tag ⁻¹' {j} ∈ P.𝒜) (bits : ι → Fin s.n → Bool)
    (hb : ∀ ω i, bits (tag ω) i = true ↔ ω ∈ s.set i) :
    s.integral P = ∑ j, (∑ i, if bits j i then s.val i else 0) * P.prob (tag ⁻¹' {j}) := by
  classical
  have he (i : Fin s.n) (j : ι) : s.set i ∩ tag ⁻¹' {j} =
        if bits j i then tag ⁻¹' {j} else ∅ := by
    ext ω
    by_cases h : tag ω = j
    · subst j
      cases hh : bits (tag ω) i
      · have miss : ω ∉ s.set i := fun z => Bool.false_ne_true (hh.symm.trans ((hb ω i).mpr z))
        simp [miss]
      · have hit := (hb ω i).mp hh
        simp [hit]
    · cases bits j i <;> simp [h]
  unfold SimpleFun.integral
  simp_rw [partition P tag hm (s.mem _),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by rw [he]; cases bits j i <;> simp [P.prob_empty])

private theorem simple_mono (s t : SimpleFun P.𝒜) (st : ∀ ω, s.eval ω ≤ t.eval ω) :
    s.integral P ≤ t.integral P := by
  classical
  let A : Fin s.n ⊕ Fin t.n → Set Ω := Sum.elim s.set t.set
  let tag (ω : Ω) (i : Fin s.n ⊕ Fin t.n) := decide (ω ∈ A i)
  have mem (i : Fin s.n ⊕ Fin t.n) : A i ∈ P.𝒜 := by cases i <;> first | apply s.mem | apply t.mem
  have hm := combined_fibers P A mem
  let left (b : (Fin s.n ⊕ Fin t.n) → Bool) (i : Fin s.n) := b (.inl i)
  let right (b : (Fin s.n ⊕ Fin t.n) → Bool) (i : Fin t.n) := b (.inr i)
  rw [simple_on_partition P s tag hm left (by intro ω i; exact decide_eq_true_iff),
      simple_on_partition P t tag hm right (by intro ω i; exact decide_eq_true_iff)]
  apply Finset.sum_le_sum
  intro b _
  by_cases he : (tag ⁻¹' {b}).Nonempty
  · obtain ⟨ω,hω⟩ := he
    change tag ω = b at hω
    subst b
    apply mul_le_mul_of_nonneg_right _ (P.prob_nonneg (hm _))
    have valS (i : Fin s.n) : (if left (tag ω) i then s.val i else 0) =
        (s.set i).indicator (fun _ => s.val i) ω := by
      change (if decide (ω ∈ s.set i) = true then _ else _) = _
      rw [if_congr decide_eq_true_iff rfl rfl]
      rfl
    have valT (i : Fin t.n) : (if right (tag ω) i then t.val i else 0) =
        (t.set i).indicator (fun _ => t.val i) ω := by
      change (if decide (ω ∈ t.set i) = true then _ else _) = _
      rw [if_congr decide_eq_true_iff rfl rfl]
      rfl
    simp_rw [valS,valT]
    exact st ω
  · rw [not_nonempty_iff_eq_empty.mp he,P.prob_empty]
    simp

private def mkSimple {ι : Type*} [Fintype ι] (v : ι → ℝ) (A : ι → Set Ω)
    (hm : ∀ i, A i ∈ P.𝒜) : SimpleFun P.𝒜 where
  n := Fintype.card ι
  val := fun i => v ((Fintype.equivFin ι).symm i)
  set := fun i => A ((Fintype.equivFin ι).symm i)
  mem := fun _ => hm _

private theorem mk_eval {ι : Type*} [Fintype ι] (v : ι → ℝ) (A : ι → Set Ω)
    (hm : ∀ i, A i ∈ P.𝒜) (ω : Ω) :
    (mkSimple P v A hm).eval ω = ∑ i, (A i).indicator (fun _ => v i) ω :=
  (Fintype.equivFin ι).symm.sum_comp (fun i => (A i).indicator (fun _ => v i) ω)

private theorem mk_integral {ι : Type*} [Fintype ι] (v : ι → ℝ) (A : ι → Set Ω)
    (hm : ∀ i, A i ∈ P.𝒜) :
    (mkSimple P v A hm).integral P = ∑ i, v i * P.prob (A i) :=
  (Fintype.equivFin ι).symm.sum_comp (fun i => v i * P.prob (A i))

private def constant (c : ℝ) := mkSimple P (fun _ : Unit => c) (fun _ => univ) (fun _ => full_mem P)
private theorem constant_eval (c : ℝ) (ω : Ω) : (constant P c).eval ω = c := by simp [constant,mk_eval]
private theorem constant_integral (c : ℝ) : (constant P c).integral P = c := by
  simp [constant,mk_integral,P.prob_univ]

private theorem bdd_simple (s : SimpleFun P.𝒜) : bddIntegral P s.eval = s.integral P := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨s,fun _ => le_rfl,rfl⟩,fun _ ⟨t,ht,e⟩ => e ▸ simple_mono P _ _ ht⟩

private theorem simple_bounded (s : SimpleFun P.𝒜) : IsBounded s.eval := by
  classical
  refine ⟨∑ i, |s.val i|,fun ω => ?_⟩
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : ω ∈ s.set i <;> simp [hi]

private def joinSimple (s t : SimpleFun P.𝒜) :=
  mkSimple P (Sum.elim s.val t.val) (Sum.elim s.set t.set) (fun i => by
    cases i <;> first | apply s.mem | apply t.mem)

private theorem join_eval (s t : SimpleFun P.𝒜) (ω : Ω) :
    (joinSimple P s t).eval ω = s.eval ω + t.eval ω := by
  rw [joinSimple,mk_eval,Fintype.sum_sum_type]
  rfl

private theorem join_integral (s t : SimpleFun P.𝒜) :
    (joinSimple P s t).integral P = s.integral P + t.integral P := by
  rw [joinSimple,mk_integral,Fintype.sum_sum_type]
  rfl

private def tagged {ι : Type*} [Fintype ι] (tag : Ω → ι) (hm : ∀ j, tag ⁻¹' {j} ∈ P.𝒜)
    (v : ι → ℝ) : SimpleFun P.𝒜 := mkSimple P v (fun j => tag ⁻¹' {j}) hm

private theorem tagged_eval {ι : Type*} [Fintype ι] (tag : Ω → ι)
    (hm : ∀ j, tag ⁻¹' {j} ∈ P.𝒜) (v : ι → ℝ) (ω : Ω) :
    (tagged P tag hm v).eval ω = v (tag ω) := by
  classical
  rw [tagged,mk_eval,Finset.sum_eq_single (tag ω)]
  · simp
  · intro j _ h
    simp [h.symm]
  · simp

private theorem tagged_preimage {ι : Type*} [Fintype ι] (tag : Ω → ι)
    (hm : ∀ j, tag ⁻¹' {j} ∈ P.𝒜) (v : ι → ℝ) (I : Set ℝ) :
    (fun ω => v (tag ω)) ⁻¹' I ∈ P.𝒜 := by
  classical
  let J := Finset.univ.filter (fun j => v j ∈ I)
  have e : (fun ω => v (tag ω)) ⁻¹' I = ⋃ j ∈ J, tag ⁻¹' {j} := by
    ext ω
    simp [J,eq_comm]
  rw [e]
  exact (union_sum P J _ (fun j _ => hm j) (fun i _ j _ hne =>
    disjoint_left.mpr (fun ω hi hj => hne ((show tag ω = i from hi).symm.trans hj)))).1

open Classical in
private theorem simple_tag (s : SimpleFun P.𝒜) :
    ∃ (tag : Ω → Fin s.n → Bool) (v : (Fin s.n → Bool) → ℝ),
      (∀ j, tag ⁻¹' {j} ∈ P.𝒜) ∧ ∀ ω, s.eval ω = v (tag ω) := by
  let tag (ω : Ω) (i : Fin s.n) := decide (ω ∈ s.set i)
  let v (b : Fin s.n → Bool) := ∑ i, if b i then s.val i else 0
  refine ⟨tag,v,combined_fibers P s.set s.mem,fun ω => Finset.sum_congr rfl (fun i _ => ?_)⟩
  by_cases h : ω ∈ s.set i <;> simp [tag,h]

private theorem simple_meas (s : SimpleFun P.𝒜) : IsMeasurable P.𝒜 s.eval := by
  obtain ⟨tag,v,hm,e⟩ := simple_tag P s
  intro I _
  simpa only [funext e] using tagged_preimage P tag hm v I

private theorem positive_simple (s : SimpleFun P.𝒜) :
    ∃ t : SimpleFun P.𝒜, ∀ ω, t.eval ω = max (s.eval ω) 0 := by
  obtain ⟨tag,v,hm,e⟩ := simple_tag P s
  exact ⟨tagged P tag hm (fun j => max (v j) 0),fun ω => (tagged_eval P _ _ _ _).trans (by rw [e ω])⟩

private theorem nn_minorant {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : a < nnIntegral P f) :
    ∃ s : SimpleFun P.𝒜, (∀ ω, 0 ≤ s.eval ω ∧ s.eval ω ≤ f ω) ∧ a < s.integral P := by
  have zeroIn : (nnLowerSet P f).Nonempty :=
    ⟨_,(constant P 0).eval,simple_meas P _,simple_bounded P _,
      fun ω => by simp [constant_eval,hf ω],rfl⟩
  obtain ⟨_,⟨g,_,_,hg,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup zeroIn ha
  let lower := {z : ℝ | ∃ s : SimpleFun P.𝒜, (∀ ω, s.eval ω ≤ g ω) ∧ z = s.integral P}
  have lowNonempty : lower.Nonempty := ⟨_,constant P 0,fun ω => (constant_eval P 0 ω).trans_le (hg ω).1,rfl⟩
  obtain ⟨_,⟨s,hs,rfl⟩,hl⟩ := exists_lt_of_lt_csSup lowNonempty hlt
  obtain ⟨t,ht⟩ := positive_simple P s
  refine ⟨t,fun ω => ⟨by rw [ht]; exact le_max_right _ _,by rw [ht]; exact max_le ((hs ω).trans (hg ω).2) (hf ω)⟩,?_⟩
  exact hl.trans_le (simple_mono P s t (fun ω => (le_max_left _ _).trans_eq (ht ω).symm))

private theorem nn_simple_le {f : Ω → ℝ} (hb : BddAbove (nnLowerSet P f))
    (s : SimpleFun P.𝒜) (hs : ∀ ω, 0 ≤ s.eval ω ∧ s.eval ω ≤ f ω) : s.integral P ≤ nnIntegral P f := by
  rw [← bdd_simple P s]
  exact le_csSup hb ⟨s.eval,simple_meas P s,simple_bounded P s,hs,rfl⟩

/-- The tail budget used in truncation: above one common threshold, every
nonnegative simple minorant of the excess has small integral. -/
private theorem tail_budget {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hb : BddAbove (nnLowerSet P f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : SimpleFun P.𝒜,
      (∀ ω, 0 ≤ s.eval ω ∧ s.eval ω ≤ max (f ω-K) 0) → s.integral P < ε := by
  obtain ⟨v,hv,near⟩ := nn_minorant P hf (show nnIntegral P f-ε < nnIntegral P f by linarith)
  obtain ⟨B,hB⟩ := simple_bounded P v
  let K := max B 0
  refine ⟨K,le_max_right _ _,fun s hs => ?_⟩
  have sum := nn_simple_le P hb (joinSimple P v s) (fun ω => by
    rw [join_eval]
    refine ⟨add_nonneg (hv ω).1 (hs ω).1,?_⟩
    by_cases low : f ω ≤ K
    · have h := (hs ω).2
      rw [max_eq_right (by linarith : f ω-K ≤ 0)] at h
      linarith [(hv ω).2]
    · have h := (hs ω).2
      rw [max_eq_left (by linarith : 0 ≤ f ω-K)] at h
      have hK : v.eval ω ≤ K := (le_abs_self _).trans ((hB ω).trans (le_max_left _ _))
      linarith)
  rw [join_integral] at sum
  linarith


/-! ### Algebra of finite-valued observations -/

private def scaleSimple (c : ℝ) (s : SimpleFun P.𝒜) : SimpleFun P.𝒜 :=
  mkSimple P (fun i => c*s.val i) s.set s.mem

private theorem scale_eval (c : ℝ) (s : SimpleFun P.𝒜) (ω : Ω) :
    (scaleSimple P c s).eval ω = c*s.eval ω := by
  classical
  rw [scaleSimple,mk_eval,SimpleFun.eval,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by by_cases h : ω ∈ s.set i <;> simp [h])

private theorem scale_integral (c : ℝ) (s : SimpleFun P.𝒜) :
    (scaleSimple P c s).integral P = c*s.integral P := by
  rw [scaleSimple,mk_integral,SimpleFun.integral,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc ..)

private def sumSimple {ι : Type*} [Fintype ι] (s : ι → SimpleFun P.𝒜) : SimpleFun P.𝒜 :=
  mkSimple P (fun j : (i : ι) × Fin (s i).n => (s j.1).val j.2)
    (fun j => (s j.1).set j.2) (fun j => (s j.1).mem j.2)

private theorem sum_eval {ι : Type*} [Fintype ι] (s : ι → SimpleFun P.𝒜) (ω : Ω) :
    (sumSimple P s).eval ω = ∑ i, (s i).eval ω := by
  rw [sumSimple,mk_eval,Fintype.sum_sigma]
  rfl

private theorem sum_integral {ι : Type*} [Fintype ι] (s : ι → SimpleFun P.𝒜) :
    (sumSimple P s).integral P = ∑ i, (s i).integral P := by
  rw [sumSimple,mk_integral,Fintype.sum_sigma]
  rfl

private def prodSimple (s t : SimpleFun P.𝒜) : SimpleFun P.𝒜 :=
  mkSimple P (fun ij : Fin s.n × Fin t.n => s.val ij.1 * t.val ij.2)
    (fun ij => s.set ij.1 ∩ t.set ij.2) (fun ij => meet_mem P (s.mem ij.1) (t.mem ij.2))

private theorem prod_eval (s t : SimpleFun P.𝒜) (ω : Ω) :
    (prodSimple P s t).eval ω = s.eval ω * t.eval ω := by
  classical
  rw [prodSimple,mk_eval,Fintype.sum_prod_type,SimpleFun.eval,SimpleFun.eval,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    by_cases h : ω ∈ s.set i <;> by_cases h' : ω ∈ t.set j <;> simp [h,h'])

private theorem integral_congr (s t : SimpleFun P.𝒜) (he : ∀ ω, s.eval ω = t.eval ω) :
    s.integral P = t.integral P :=
  le_antisymm (simple_mono P _ _ (fun ω => (he ω).le)) (simple_mono P _ _ (fun ω => (he ω).ge))

private def weight (E : Set Ω) (hE : E ∈ P.𝒜) (c : ℝ) :=
  mkSimple P (fun _ : Unit => c) (fun _ => E) (fun _ => hE)

private theorem weight_eval (E : Set Ω) (hE : E ∈ P.𝒜) (c : ℝ) (ω : Ω) :
    (weight P E hE c).eval ω = E.indicator (fun _ => c) ω := by simp [weight,mk_eval]

private theorem weight_integral (E : Set Ω) (hE : E ∈ P.𝒜) (c : ℝ) :
    (weight P E hE c).integral P = c * P.prob E := by simp [weight,mk_integral]

private theorem pairFactor {X : ℕ → Ω → ℝ} (h : Indep P X) {i j : ℕ} (hne : i ≠ j)
    {A B : Set ℝ} (ha : A.OrdConnected) (hb : B.OrdConnected) :
    P.prob ((X i ⁻¹' A) ∩ (X j ⁻¹' B)) = P.prob (X i ⁻¹' A) * P.prob (X j ⁻¹' B) := by
  classical
  let I (m : ℕ) := if m=i then A else B
  have hc (m : ℕ) (_ : m ∈ ({i,j}:Finset ℕ)) : (I m).OrdConnected := by
    dsimp [I]; split <;> assumption
  simpa [I,hne,hne.symm] using h {i,j} I hc

private theorem tagged_integral {ι : Type*} [Fintype ι] (tag : Ω → ι)
    (hm : ∀ j, tag ⁻¹' {j} ∈ P.𝒜) (v : ι → ℝ) :
    (tagged P tag hm v).integral P = ∑ j, v j * P.prob (tag ⁻¹' {j}) :=
  mk_integral P _ _ _

private def observed {ι : Type*} [Fintype ι] (X : Ω → ℝ) (mX : IsMeasurable P.𝒜 X)
    (tag : ℝ → ι) (ht : ∀ j, (tag ⁻¹' {j}).OrdConnected) (v : ι → ℝ) :=
  tagged P (tag ∘ X) (fun j => mX _ (ht j)) v

private theorem observed_eval {ι : Type*} [Fintype ι] (X : Ω → ℝ) (mX : IsMeasurable P.𝒜 X)
    (tag : ℝ → ι) (ht : ∀ j, (tag ⁻¹' {j}).OrdConnected) (v : ι → ℝ) (ω : Ω) :
    (observed P X mX tag ht v).eval ω = v (tag (X ω)) := tagged_eval P _ _ _ _

private theorem observed_same {ι : Type*} [Fintype ι] {X Y : Ω → ℝ} (mX : IsMeasurable P.𝒜 X)
    (mY : IsMeasurable P.𝒜 Y) (h : IdentDist P X Y) (tag : ℝ → ι) (ht : ∀ j, (tag ⁻¹' {j}).OrdConnected)
    (v : ι → ℝ) : (observed P X mX tag ht v).integral P = (observed P Y mY tag ht v).integral P := by
  unfold observed
  rw [tagged_integral,tagged_integral]
  exact Finset.sum_congr rfl (fun j _ => congrArg (v j * ·) (h _ (ht j)))

private theorem observed_pair {ι : Type*} [Fintype ι] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, IsMeasurable P.𝒜 (X i)) (hind : Indep P X) {i j : ℕ} (hne : i ≠ j)
    (tag : ℝ → ι) (ht : ∀ j, (tag ⁻¹' {j}).OrdConnected) (v : ι → ℝ) :
    let Y k := observed P (X k) (hm k) tag ht v
    (prodSimple P (Y i) (Y j)).integral P = (Y i).integral P * (Y j).integral P := by
  classical
  dsimp only
  let both (ω : Ω) := (tag (X i ω),tag (X j ω))
  have cell (k : ι × ι) : both ⁻¹' {k} = (X i ⁻¹' (tag ⁻¹' {k.1})) ∩ (X j ⁻¹' (tag ⁻¹' {k.2})) := by
    ext ω
    simp [both,Prod.ext_iff]
  have mem (k : ι × ι) : both ⁻¹' {k} ∈ P.𝒜 := by rw [cell]; exact meet_mem P (hm _ _ (ht _)) (hm _ _ (ht _))
  let joint := tagged P both mem (fun k => v k.1*v k.2)
  have e : (prodSimple P (observed P (X i) (hm i) tag ht v) (observed P (X j) (hm j) tag ht v)).integral P =
      joint.integral P := integral_congr P _ _ (fun ω => by simp only [prod_eval,observed_eval,joint,tagged_eval,both])
  rw [e]
  simp only [joint,observed,tagged_integral,Fintype.sum_prod_type,Finset.sum_mul_sum,cell]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [pairFactor P hind hne (ht a) (ht b)]
  change _ = (v a * P.prob (X i ⁻¹' (tag ⁻¹' {a}))) * (v b * P.prob (X j ⁻¹' (tag ⁻¹' {b})))
  ring

/-- Pairwise independence kills all off-diagonal terms in the centered square. -/
private theorem second_moment {ι : Type*} [Fintype ι] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, IsMeasurable P.𝒜 (X i)) (hid : ∀ i, IdentDist P (X i) (X 0)) (hind : Indep P X)
    (tag : ℝ → ι) (ht : ∀ j, (tag ⁻¹' {j}).OrdConnected) (v : ι → ℝ) (n : ℕ) :
    let m := (observed P (X 0) (hm 0) tag ht v).integral P
    ∃ S : SimpleFun P.𝒜, (∀ ω, S.eval ω = (∑ i : Fin n, (v (tag (X i ω)) - m))^2) ∧
      S.integral P ≤ n * ∑ j, (v j-m)^2 := by
  classical
  dsimp only
  let m := (observed P (X 0) (hm 0) tag ht v).integral P
  let u := fun j => v j-m
  let Y k := observed P (X k) (hm k) tag ht u
  have zero (i : ℕ) : (Y i).integral P = 0 := by
    rw [show (Y i).integral P = (Y 0).integral P from observed_same P _ _ (hid i) tag ht u]
    let prob := fun j => P.prob ((tag ∘ X 0) ⁻¹' {j})
    have total : ∑ j, prob j = 1 := fibers_total P _ (fun j => hm 0 _ (ht j))
    change (observed P (X 0) (hm 0) tag ht u).integral P = 0
    simp only [observed,tagged_integral]
    change (∑ j, (v j-m)*prob j) = 0
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,total,mul_one]
    have em : m = ∑ j, v j*prob j := tagged_integral P _ _ _
    rw [em,sub_self]
  let S := sumSimple P (fun i : Fin n => sumSimple P (fun j : Fin n => prodSimple P (Y i) (Y j)))
  refine ⟨S,fun ω => ?_,?_⟩
  · simp only [S,sum_eval,prod_eval,Y,observed_eval,u,m,pow_two,Finset.sum_mul_sum]
  · simp only [S,sum_integral]
    let B := ∑ j, (u j)^2
    have bound (i : Fin n) : ∑ j : Fin n, (prodSimple P (Y i) (Y j)).integral P ≤ B := by
      rw [Finset.sum_eq_single i]
      · rw [← constant_integral P B]
        apply simple_mono
        intro ω
        rw [prod_eval,constant_eval]
        rw [← sq]
        simp only [Y,observed_eval]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ _)
      · intro j _ hji
        rw [show (prodSimple P (Y i) (Y j)).integral P = _ from
          observed_pair P hm hind (fun e => hji (Fin.ext e.symm)) tag ht u,zero,zero,mul_zero]
      · simp
    exact (Finset.sum_le_sum (fun i _ => bound i)).trans_eq (by simp [B,u,m])

/-! ### Clipping and rounding on intervals -/

private def grid (d : ℝ) (N : ℕ) (x : ℝ) : Fin (N+1) :=
  ⟨min ⌊x/d⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩

private def value (d : ℝ) {N : ℕ} (j : Fin (N+1)) : ℝ := d*j.val

private theorem grid_mono {d : ℝ} (hd : 0 < d) (N : ℕ) : Monotone (grid d N) :=
  fun _ _ h => min_le_min_right _ (Nat.floor_mono (div_le_div_of_nonneg_right h hd.le))

private theorem grid_est {d : ℝ} (hd : 0 < d) (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ value d (grid d N x) ∧ value d (grid d N x) ≤ x ∧
      min x (d*N) ≤ value d (grid d N x) + d := by
  have hf := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le))
  have htop := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/d))
  dsimp [value,grid]
  by_cases h : ⌊x/d⌋₊ ≤ N
  · rw [min_eq_left h]
    exact ⟨by positivity,by linarith,(min_le_left _ _).trans (by linarith)⟩
  · rw [min_eq_right (by omega : N ≤ ⌊x/d⌋₊)]
    have h' : (N:ℝ) ≤ ⌊x/d⌋₊ := by exact_mod_cast (by omega : N ≤ ⌊x/d⌋₊)
    refine ⟨by positivity,?_,(min_le_right _ _).trans (by linarith)⟩
    exact (mul_le_mul_of_nonneg_left h' hd.le).trans (by linarith)

private def posPart (x : ℝ) := max x 0
private def negPart (x : ℝ) := max (-x) 0
private def pairTag (d : ℝ) (N : ℕ) (x : ℝ) := (grid d N x, grid d N (-x))
private theorem pairCell {d : ℝ} (hd : 0 < d) (N : ℕ) (j : Fin (N+1) × Fin (N+1)) :
    (pairTag d N ⁻¹' {j}).OrdConnected := by
  have hp := (ordConnected_singleton (a := j.1)).preimage_mono (grid_mono hd N)
  have hn := (ordConnected_singleton (a := j.2)).preimage_anti ((grid_mono hd N).comp_antitone (f := fun x : ℝ => -x) (fun _ _ h => neg_le_neg h))
  have eqn : pairTag d N ⁻¹' {j} = (grid d N ⁻¹' {j.1}) ∩ ((fun x : ℝ => grid d N (-x)) ⁻¹' {j.2}) := by
    ext x
    simp [pairTag,Prod.ext_iff]
  rw [eqn]
  exact hp.inter hn

private theorem grid_parts {d : ℝ} (hd : 0 < d) (N : ℕ) (x : ℝ) :
    grid d N x = grid d N (posPart x) := by
  by_cases h : 0 ≤ x
  · simp [posPart,max_eq_left h]
  · simp [grid,posPart,max_eq_right (le_of_not_ge h),Nat.floor_eq_zero.mpr
      (show x/d < 1 by apply (div_lt_iff₀ hd).mpr; linarith)]

private theorem grid_nonpos {d : ℝ} (hd : 0 < d) (N : ℕ) {x : ℝ} (hx : x ≤ 0) :
    value d (grid d N x) = 0 := by
  simp [grid,value,Nat.floor_eq_zero.mpr (show x/d < 1 by apply (div_lt_iff₀ hd).mpr; linarith)]

private def cutTag (d : ℝ) (M : ℕ) (K x : ℝ) := (grid d M (x-K),grid d M (-x-K))
private theorem cutCell {d : ℝ} (hd : 0 < d) (M : ℕ) (K : ℝ) (j : Fin (M+1) × Fin (M+1)) :
    (cutTag d M K ⁻¹' {j}).OrdConnected := by
  have hp : Monotone (fun x : ℝ => grid d M (x-K)) := fun _ _ h => grid_mono hd M (by linarith)
  have hn : Antitone (fun x : ℝ => grid d M (-x-K)) := fun _ _ h => grid_mono hd M (by linarith)
  have eqn : cutTag d M K ⁻¹' {j} = ((fun x : ℝ => grid d M (x-K)) ⁻¹' {j.1}) ∩
      ((fun x : ℝ => grid d M (-x-K)) ⁻¹' {j.2}) := by ext x; simp [cutTag,Prod.ext_iff]
  rw [eqn]
  exact ((ordConnected_singleton (a := j.1)).preimage_mono hp).inter
    ((ordConnected_singleton (a := j.2)).preimage_anti hn)

private def signedValue (d : ℝ) {N : ℕ} (j : Fin (N+1) × Fin (N+1)) := value d j.1 - value d j.2
private def tailValue (d : ℝ) {M : ℕ} (j : Fin (M+1) × Fin (M+1)) := value d j.1 + value d j.2

private theorem signed_error {d : ℝ} (hd : 0 < d) (N : ℕ) (x : ℝ) :
    |x - signedValue d (pairTag d N x)| = |x| - value d (grid d N |x|) := by
  dsimp only [signedValue,pairTag]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx,grid_nonpos hd N (neg_nonpos.mpr hx),sub_zero,
        abs_of_nonneg (sub_nonneg.mpr (grid_est hd N x hx).2.1)]
  · have h : x ≤ 0 := by linarith
    rw [abs_of_nonpos h,grid_nonpos hd N h,zero_sub,sub_neg_eq_add,abs_of_nonpos]
    · ring
    · linarith [(grid_est hd N (-x) (neg_nonneg.mpr h)).2.1]

private theorem tail_mag {d K : ℝ} (hd : 0 < d) (M : ℕ) (hK : 0 ≤ K) (x : ℝ) :
    tailValue d (cutTag d M K x) = value d (grid d M (max (|x|-K) 0)) := by
  dsimp only [tailValue,cutTag]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx,grid_nonpos hd M (by linarith : -x-K ≤ 0),add_zero]
    exact congrArg (value d) (grid_parts hd M (x-K))
  · rw [abs_of_nonpos (by linarith : x ≤ 0),grid_nonpos hd M (by linarith : x-K ≤ 0),zero_add]
    exact congrArg (value d) (grid_parts hd M (-x-K))

private theorem cap_error {d L : ℝ} (hd : 0 < d) (N M : ℕ) (hL : L ≤ d*M) (x : ℝ) :
    min |x-signedValue d (pairTag d N x)| L ≤ tailValue d (cutTag d M (d*N) x) + 2*d := by
  rw [signed_error hd,tail_mag hd M (by positivity)]
  have good := (grid_est hd N |x| (abs_nonneg _)).2.2
  have tail := (grid_est hd M (max (|x|-d*N) 0) (le_max_right ..)).2.2
  have non := (grid_est hd M (max (|x|-d*N) 0) (le_max_right ..)).1
  by_cases hx : |x| ≤ d*N
  · rw [min_eq_left hx] at good
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right (by linarith : d*N ≤ |x|)] at good
    rw [max_eq_left (by linarith : 0 ≤ |x|-d*N)] at tail non ⊢
    by_cases hc : |x|-d*N ≤ d*M
    · rw [min_eq_left hc] at tail
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right (by linarith : d*M ≤ |x|-d*N)] at tail
      exact (min_le_right _ _).trans (by linarith)

private theorem grid_center {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hb : BddAbove (nnLowerSet P f))
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∃ K : ℝ, ∀ N : ℕ, K ≤ d*N → ∀ s : SimpleFun P.𝒜,
      (∀ ω, s.eval ω = value d (grid d N (f ω))) →
      nnIntegral P f - (η+d) ≤ s.integral P ∧ s.integral P ≤ nnIntegral P f := by
  obtain ⟨v,hv,near⟩ := nn_minorant P hf (show nnIntegral P f-η < nnIntegral P f by linarith)
  obtain ⟨B,hB⟩ := simple_bounded P v
  refine ⟨B,fun N hN s he => ⟨?_,?_⟩⟩
  · have dom := simple_mono P v (joinSimple P s (constant P d)) (fun ω => by
      rw [join_eval,constant_eval,he]
      apply le_trans _ (grid_est hd N _ (hf ω)).2.2
      exact le_min (hv ω).2 ((le_abs_self _).trans ((hB ω).trans hN)))
    rw [join_integral,constant_integral] at dom
    linarith
  · exact nn_simple_le P hb s (fun ω => by rw [he]; exact ⟨(grid_est hd N _ (hf ω)).1,(grid_est hd N _ (hf ω)).2.1⟩)

private theorem nn_bdd_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω)
    (hb : BddAbove (nnLowerSet P g)) : BddAbove (nnLowerSet P f) := by
  apply hb.mono
  rintro _ ⟨s,hm,hs,hl,e⟩
  exact ⟨s,hm,hs,fun ω => ⟨(hl ω).1,((hl ω).2).trans (h ω)⟩,e⟩

private theorem deviation_mem {X : ℕ → Ω → ℝ}
    (hs : ∀ n, IsMeasurable P.𝒜 (fun ω => ∑ i ∈ Finset.range n, X i ω)) {n : ℕ} (hn : 0 < n)
    (μ ε : ℝ) : {ω | ε ≤ |(∑ i : Fin n, X i ω)/(n:ℝ)-μ|} ∈ P.𝒜 := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  let a := (μ-ε)*(n:ℝ)
  let b := (μ+ε)*(n:ℝ)
  have e : {ω | ε ≤ |(∑ i : Fin n, X i ω)/(n:ℝ)-μ|} =
      ((fun ω => ∑ i ∈ Finset.range n, X i ω) ⁻¹' Ioo a b)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq,mem_compl_iff,mem_preimage,mem_Ioo,← Fin.sum_univ_eq_sum_range]
    rw [← not_lt,abs_lt]
    apply not_congr
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨(lt_div_iff₀ pos).mp (by linarith),(div_lt_iff₀ pos).mp (by linarith)⟩
    · rintro ⟨h1,h2⟩
      have e1 := (lt_div_iff₀ pos).mpr h1
      have e2 := (div_lt_iff₀ pos).mpr h2
      constructor <;> linarith
  rw [e]
  exact P.compl_mem (hs n _ ordConnected_Ioo)

/-- A deviation forces a large centered square or a large sum of capped errors. -/
private theorem sample_bound {n : ℕ} (hn : 0 < n) (x y t : Fin n → ℝ)
    {m μ ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hwidth : 8*d ≤ ε)
    (hmean : |m-μ| ≤ ε/4) (ht : ∀ i, 0 ≤ t i)
    (hcap : ∀ i, min |x i-y i| (n*ε) ≤ t i+2*d)
    (bad : ε ≤ |(∑ i, x i)/(n:ℝ)-μ|) :
    1 ≤ ((∑ i, (y i-m))^2)/(n*ε/4)^2 + (∑ i, t i)/(n*ε/4) := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  let c : ℝ := n*ε/4
  have hc : 0 < c := by dsimp [c]; positivity
  have st : 0 ≤ ∑ i, t i := Finset.sum_nonneg (fun i _ => ht i)
  by_contra! hh
  change ((∑ i, (y i-m))^2)/c^2 + (∑ i, t i)/c < 1 at hh
  have ltT : (∑ i, t i) < c := (div_lt_one hc).mp
    (by linarith [div_nonneg (sq_nonneg (∑ i, (y i-m))) (sq_nonneg c)])
  have ltS : |∑ i, (y i-m)| < c := abs_lt_of_sq_lt_sq
    ((div_lt_one (sq_pos_of_pos hc)).mp (by linarith [div_nonneg st hc.le])) hc.le
  have uncapped (i : Fin n) : |x i-y i| ≤ t i+2*d := by
    have hti := Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
    have hsmall : t i+2*d < n*ε := by dsimp [c] at ltT; nlinarith [mul_le_mul_of_nonneg_right one hε.le]
    rcases le_total |x i-y i| (n*ε) with h|h
    · simpa [min_eq_left h] using hcap i
    · have contra := hcap i; rw [min_eq_right h] at contra; linarith
  have sumerr : |∑ i, (x i-y i)| ≤ (∑ i, t i)+n*(2*d) := calc
    _ ≤ ∑ i, |x i-y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (t i+2*d) := Finset.sum_le_sum (fun i _ => uncapped i)
    _ = _ := by simp [Finset.sum_add_distrib]
  have identity : (∑ i, x i)-n*μ =
      (∑ i, (x i-y i)) + (∑ i, (y i-m)) + n*(m-μ) := by
    simp [Finset.sum_sub_distrib]; ring
  have tri : |(∑ i, x i)-n*μ| ≤ |∑ i, (x i-y i)|+|∑ i, (y i-m)|+n*|m-μ| := by
    rw [identity]
    calc
      _ ≤ |∑ i, (x i-y i)| + |∑ i, (y i-m)| + |(n:ℝ)*(m-μ)| :=
        (abs_add_le ..).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = _ := by rw [abs_mul,abs_of_nonneg pos.le]
  have lower : n*ε ≤ |(∑ i, x i)-n*μ| := by
    have h := mul_le_mul_of_nonneg_right bad pos.le
    rw [← abs_of_nonneg pos.le,← abs_mul] at h
    have eqn : ((∑ i, x i)/(n:ℝ)-μ)*(n:ℝ) = (∑ i, x i)-n*μ := by field_simp
    simpa [eqn,mul_comm] using h
  dsimp [c] at ltT ltS
  nlinarith [mul_le_mul_of_nonneg_left hmean pos.le,mul_le_mul_of_nonneg_left hwidth pos.le]

private theorem choose_grid {X : Ω → ℝ} (hm : IsMeasurable P.𝒜 X) (hi : IsIntegrable P X)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∃ N : ℕ, let tag := pairTag d N
      let m := (observed P X hm tag (pairCell hd N) (signedValue d)).integral P
      |m-faIntegral P X| ≤ 4*d ∧ ∀ s : SimpleFun P.𝒜,
        (∀ ω, 0 ≤ s.eval ω ∧ s.eval ω ≤ max (|X ω|-d*N) 0) → s.integral P < η := by
  have hp := nn_bdd_mono P (f := fun ω => posPart (X ω)) (g := fun ω => |X ω|)
    (fun ω => max_le (le_abs_self _) (abs_nonneg _)) hi.2
  have hn := nn_bdd_mono P (f := fun ω => negPart (X ω)) (g := fun ω => |X ω|)
    (fun ω => max_le (neg_le_abs _) (abs_nonneg _)) hi.2
  obtain ⟨B₁,h₁⟩ := grid_center P (fun ω => le_max_right (X ω) 0) hp hd hd
  obtain ⟨B₂,h₂⟩ := grid_center P (fun ω => le_max_right (-X ω) 0) hn hd hd
  obtain ⟨B,_,tail⟩ := tail_budget P (fun ω => abs_nonneg (X ω)) hi.2 hη
  obtain ⟨N,hN⟩ := exists_nat_ge (max B (max B₁ B₂)/d)
  have bound : max B (max B₁ B₂) ≤ d*N := (div_le_iff₀ hd).mp hN |>.trans_eq (mul_comm ..)
  let pos := observed P X hm (pairTag d N) (pairCell hd N) (fun j => value d j.1)
  let neg := observed P X hm (pairTag d N) (pairCell hd N) (fun j => value d j.2)
  have c1 := h₁ N ((le_max_left B₁ B₂).trans ((le_max_right ..).trans bound)) pos
    (fun ω => by dsimp only [pos]; rw [observed_eval]; exact congrArg (value d) (grid_parts hd N (X ω)))
  have c2 := h₂ N ((le_max_right B₁ B₂).trans ((le_max_right ..).trans bound)) neg
    (fun ω => by dsimp only [neg]; rw [observed_eval]; exact congrArg (value d) (grid_parts hd N (-X ω)))
  refine ⟨N,?_,fun s hs => tail s (fun ω => ⟨(hs ω).1,((hs ω).2).trans
    (max_le_max_right _ (sub_le_sub_left ((le_max_left ..).trans bound) _))⟩)⟩
  have e : (observed P X hm (pairTag d N) (pairCell hd N) (signedValue d)).integral P =
      pos.integral P-neg.integral P := by
    simp only [pos,neg,observed,tagged_integral,signedValue,sub_mul,Finset.sum_sub_distrib]
  rw [e,faIntegral,abs_le]
  constructor <;> linarith [c1.1,c1.2,c2.1,c2.2]

theorem weakLaw {X : ℕ → Ω → ℝ} (hm : ∀ i, IsMeasurable P.𝒜 (X i))
    (hs : ∀ n, IsMeasurable P.𝒜 (fun ω => ∑ i ∈ Finset.range n, X i ω))
    (hid : ∀ i, IdentDist P (X i) (X 0)) (hind : Indep P X) (hi : IsIntegrable P (X 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P.prob {ω | ε ≤ |(∑ i : Fin n, X i ω)/(n:ℝ)-faIntegral P (X 0)|}) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro a ha
  let d := ε/32
  let η := a*ε/16
  have hd : 0 < d := by dsimp [d]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,hmean,htail⟩ := choose_grid P (hm 0) hi hd hη
  let tag := pairTag d N
  let v := signedValue d (N := N)
  let μ := faIntegral P (X 0)
  let m := (observed P (X 0) (hm 0) tag (pairCell hd N) v).integral P
  let V := ∑ j, (v j-m)^2
  let C := 16*V/ε^2
  have lim := (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds (show 0 < a/2 by positivity))
  filter_upwards [eventually_gt_atTop (0:ℕ),lim] with n hn hsmall
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  let E := {ω | ε ≤ |(∑ i : Fin n, X i ω)/(n:ℝ)-μ|}
  have hE : E ∈ P.𝒜 := deviation_mem P hs hn _ _
  let c := (n:ℝ)*ε/4
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨M,hM⟩ := exists_nat_ge ((n:ℝ)*ε/d)
  have cap : n*ε ≤ d*M := ((div_le_iff₀ hd).mp hM).trans_eq (mul_comm ..)
  let K : ℝ := d*N
  let tail (i : ℕ) := observed P (X i) (hm i) (cutTag d M K) (cutCell hd M K) (tailValue d)
  have te (i : ℕ) (ω : Ω) : (tail i).eval ω = tailValue d (cutTag d M K (X i ω)) := observed_eval P _ _ _ _ _ _
  have t0 := htail (tail 0) (fun ω => by
    rw [te,tail_mag hd M (show 0 ≤ K by dsimp [K]; positivity)]
    have est := grid_est hd M (max (|X 0 ω|-K) 0) (le_max_right ..)
    exact ⟨est.1,est.2.1⟩)
  have ti (i : ℕ) : (tail i).integral P ≤ η :=
    (observed_same P (hm i) (hm 0) (hid i) (cutTag d M K) (cutCell hd M K) (tailValue d)).le.trans t0.le
  let T := sumSimple P (fun i : Fin n => tail i.val)
  have intT : T.integral P ≤ n*η := by
    simp only [T,sum_integral]
    exact (Finset.sum_le_sum (fun i _ => ti i.val)).trans_eq (by simp)
  obtain ⟨S,sval,sint⟩ := second_moment P hm hid hind tag (pairCell hd N) v n
  change S.integral P ≤ n*V at sint
  let bound := joinSimple P (scaleSimple P (c^2)⁻¹ S) (scaleSimple P c⁻¹ T)
  have tot : P.prob E ≤ bound.integral P := by
    have dom := simple_mono P (weight P E hE 1) bound (fun ω => by
      simp only [weight_eval,bound,join_eval,scale_eval,sval,T,sum_eval]
      have tpos (i : Fin n) : 0 ≤ (tail i.val).eval ω := by
        rw [te,tail_mag hd M (show 0 ≤ K by dsimp [K]; positivity)]
        exact (grid_est hd M _ (le_max_right ..)).1
      by_cases he : ω ∈ E
      · rw [Set.indicator_of_mem he]
        have est := sample_bound hn (fun i => X i ω) (fun i => v (tag (X i ω)))
          (fun i => (tail i.val).eval ω) (m := m) hε hd
          (by dsimp [d]; linarith) (hmean.trans (by dsimp [d]; linarith)) tpos
          (fun i => (cap_error hd N M cap (X i ω)).trans_eq (by rw [te])) he
        simpa only [div_eq_inv_mul,c,m] using est
      · rw [Set.indicator_of_notMem he]
        exact add_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
          (mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun i _ => tpos i)))
    simpa only [weight_integral,one_mul] using dom
  have pr : P.prob E ≤ C/(n:ℝ) + a/4 := calc
    _ ≤ bound.integral P := tot
    _ = (c^2)⁻¹*S.integral P + c⁻¹*T.integral P := by simp only [bound,join_integral,scale_integral]
    _ ≤ (c^2)⁻¹*(n*V) + c⁻¹*(n*η) :=
      add_le_add (mul_le_mul_of_nonneg_left sint (by positivity)) (mul_le_mul_of_nonneg_left intT (by positivity))
    _ = _ := by dsimp [c,C,η]; field_simp; ring
  change C/(n:ℝ) < a/2 at hsmall
  change dist (P.prob E) 0 < a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (P.prob_nonneg hE)]
  linarith


end OMA.FiniteLaw

theorem OMA.solution : type_of% @OMA.S_mo_492423.main := by
  intro Ω P X hm hs hid hind hi ε hε
  simpa only [← Fin.sum_univ_eq_sum_range] using OMA.FiniteLaw.weakLaw P hm hs hid hind hi hε
