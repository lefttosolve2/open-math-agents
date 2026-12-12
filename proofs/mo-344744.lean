import OMAStatements.S_mo_344744
import Mathlib

-- Problem: mo-344744
-- Upstream: https://mathoverflow.net/questions/344744
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_344744
open OMA.S_mo_344744
variable {g : Nat} {u v : Weight g}

lemma rr (i : Fin g) : revFin (revFin i) = i := by
  ext
  simp only [revFin]
  omega

lemma re (i j : Fin g) : revFin i = j ↔ i = revFin j :=
  ⟨fun h => by rw [← h, rr], fun h => by rw [h, rr]⟩

def rel (g : Nat) : WeylCg g := ⟨fun _ => false, revFin, revFin, rr, rr⟩

lemma dd (x : Weight g) : dualWeight (dualWeight x) = x := by
  funext i
  simp [dualWeight, rr]

lemma dr (h : IsLeviPosRoot u) : IsLeviPosRoot (dualWeight u) := by
  obtain ⟨i,j,h,rfl⟩ := h
  refine ⟨revFin j, revFin i, by simp only [revFin]; omega, ?_⟩
  funext t
  simp only [dualWeight, subWeight, basisWeight, re]
  omega

lemma sr (h : IsSiegelPosRoot u) : IsSiegelPosRoot (fun i => u (revFin i)) := by
  obtain ⟨i,j,h,rfl⟩ := h
  refine ⟨revFin j, revFin i, by simp only [revFin]; omega, ?_⟩
  funext t
  simp only [addWeight, basisWeight, re]
  omega

lemma dc (h : InMPosCone u) : InMPosCone (dualWeight u) := by
  induction h with
  | zero => exact .zero
  | @add x a _ ha ih =>
    rw [show dualWeight (addWeight x a) = addWeight (dualWeight x) (dualWeight a) by
      funext i; simp only [dualWeight, addWeight]; omega]
    exact .add ih (dr ha)

def ht (x : Weight g) := ∑ i : Fin g, ((g : ℤ) - i.val) * x i

lemma hadd (x y : Weight g) : ht (addWeight x y) = ht x + ht y := by
  simp [ht, addWeight, mul_add, Finset.sum_add_distrib]

lemma hsub (x y : Weight g) : ht (subWeight x y) = ht x - ht y := by
  simp [ht, subWeight, mul_sub, Finset.sum_sub_distrib]

lemma hb (i : Fin g) : ht (basisWeight i) = (g : ℤ) - i.val := by
  simp [ht, basisWeight]

lemma hp (h : IsGPosRoot u) : 0 < ht u := by
  rcases h with ⟨i,j,h,rfl⟩ | ⟨i,j,h,rfl⟩
  · rw [hsub,hb,hb]; omega
  · rw [hadd,hb,hb]; omega

lemma gn (h : InGPosCone u) : 0 ≤ ht u := by
  induction h with
  | zero => simp [ht, zeroWeight]
  | add _ ha ih => rw [hadd]; exact add_nonneg ih (hp ha).le

lemma mp (h : InMPosCone u) : u = zeroWeight g ∨ 0 < ht u := by
  induction h with
  | zero => exact Or.inl rfl
  | add _ ha ih =>
    right
    rw [hadd]
    apply add_pos_of_nonneg_of_pos _ (hp (.inl ha))
    rcases ih with rfl | ih
    · simp [ht, zeroWeight]
    · exact ih.le

lemma ws (x : Weight g) : weightSum x = ∑ i, x i := by
  have aux (n : Nat) (h : n ≤ g) :
      weightSumAux x n h = ∑ i : Fin n, x (Fin.castLE h i) := by
    induction n with
    | zero => simp [weightSumAux]
    | succ n ih =>
      rw [weightSumAux, Fin.sum_univ_castSucc, ih]
      rfl
  simpa [weightSum] using aux g le_rfl

lemma gs (h : InGPosCone u) : 0 ≤ weightSum u ∧ weightSum u % 2 = 0 := by
  simp only [ws] at *
  induction h with
  | zero => simp [zeroWeight]
  | add _ ha ih =>
    rcases ha with ⟨i,j,_,rfl⟩ | ⟨i,j,_,rfl⟩ <;>
      simp [addWeight, subWeight, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        basisWeight] <;> omega

lemma eqb (x y : Weight g) : weightEqb x y = true ↔ x = y := by
  have aux (n : Nat) (h : n ≤ g) :
      weightEqAux x y n h = true ↔ ∀ i : Fin g, i.val < n → x i = y i := by
    induction n with
    | zero => simp [weightEqAux]
    | succ n ih =>
      rw [weightEqAux, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨a,b⟩ i hi
        by_cases e : i.val = n
        · rwa [show i = ⟨n,h⟩ from Fin.ext e]
        exact a i (by omega)
      · exact fun a => ⟨fun i hi => a i (by omega), a ⟨n,h⟩ (by simp)⟩
  rw [weightEqb, aux]
  exact ⟨fun h => funext fun i => h i i.isLt, by rintro rfl; simp⟩

variable {k : Weight g} (V : GWeightModule g k)

lemma vd (x : Weight g) : V.mult (dualWeight x) = V.mult x :=
  V.weyl_inv (rel g) x

lemma topEq (h : 0 < V.mult u) (c : InMPosCone (subWeight u k)) : u = k := by
  have a := gn (V.support_le u h)
  rw [hsub] at a
  rcases mp c with b | b
  · funext i
    exact sub_eq_zero.mp (congrFun b i)
  rw [hsub] at b
  omega

lemma above (h : IsLeviPosRoot u) : V.mult (addWeight k u) = 0 := by
  by_contra! e
  have a := gn (V.support_le _ (Nat.pos_of_ne_zero e))
  rw [hsub, hadd] at a
  have := hp (.inl h)
  omega

lemma countOne (D : LeviDecomposition V) (x : Weight g) (hx : V.mult x = 1)
    (htop : ∀ y, 0 < V.mult y → InMPosCone (subWeight y x) → y = x) :
    constituentCount D.constituents x = 1 := by
  have pos (c : MConstituent g) (hc : c ∈ D.constituents) : 0 < V.mult c.hw := by
    rw [D.sum_mult]
    have a : 1 ∈ D.constituents.map (fun d => d.mod.mult c.hw) :=
      List.mem_map.mpr ⟨c,hc,c.mod.mult_highest⟩
    exact List.single_le_sum (fun n _ => Nat.zero_le n) _ a
  rw [← hx, D.sum_mult]
  generalize D.constituents = cs at pos ⊢
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [constituentCount, List.map_cons, List.sum_cons, eqb,
      ih (fun d hd => pos d (List.mem_cons_of_mem _ hd))]
    by_cases e : c.hw = x
    · subst x
      simp [c.mod.mult_highest]
    have z : c.mod.mult x = 0 := by
      by_contra! h
      exact e (htop _ (pos c (by simp)) (c.mod.support_le x (Nat.pos_of_ne_zero h)))
    simp [e,z]

lemma counts (D : LeviDecomposition V) :
    constituentCount D.constituents k = 1 ∧
    constituentCount D.constituents (dualWeight k) = 1 := by
  refine ⟨countOne V D k V.mult_highest (fun _ => topEq V),
    countOne V D _ ((vd V k).trans V.mult_highest) ?_⟩
  intro y hy hc
  have a := dc hc
  rw [show dualWeight (subWeight y (dualWeight k)) = subWeight (dualWeight y) k by
    funext i; simp only [dualWeight, subWeight, rr]; omega] at a
  rw [← dd y, topEq V (by rwa [vd]) a]

lemma bounds (x : Weight g) (h : 0 < V.mult x) :
    -weightSum k ≤ weightSum x ∧ weightSum x ≤ weightSum k ∧
    (weightSum k - weightSum x) % 2 = 0 := by
  have a := gs (V.support_le x h)
  have b := gs (V.support_le (negWeight x) (by
    change 0 < V.mult (weylAct ⟨fun _ => false,id,id,fun _ => rfl,fun _ => rfl⟩ x)
    rwa [V.weyl_inv]))
  simp only [ws, subWeight, negWeight, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at *
  omega

def P (x : Weight g) := ∃ i, x = basisWeight i

lemma exclusive (h : P u) : ¬ P (negWeight u) := by
  obtain ⟨i,rfl⟩ := h
  rintro ⟨j,e⟩
  have a := congrFun e i
  simp [negWeight,basisWeight] at a
  split at a <;> omega

lemma nn (x : Weight g) : negWeight (negWeight x) = x := by
  funext i; simp [negWeight]

lemma orbit (w : WeylCg g) (x : Weight g) (h : P x ∨ P (negWeight x)) :
    P (weylAct w x) ∨ P (negWeight (weylAct w x)) := by
  have aux (i : Fin g) : P (weylAct w (basisWeight i)) ∨
      P (negWeight (weylAct w (basisWeight i))) := by
    have e (j : Fin g) : w.invPerm j = i ↔ j = w.perm i :=
      ⟨fun h => by rw [← h, w.right_inv], fun h => by rw [h, w.left_inv]⟩
    cases s : w.signs (w.perm i) with
    | true =>
      left
      refine ⟨w.perm i, ?_⟩
      funext j
      by_cases a : j = w.perm i <;> simp [weylAct,basisWeight,e,a,s]
    | false =>
      right
      refine ⟨w.perm i, ?_⟩
      funext j
      by_cases a : j = w.perm i <;> simp [negWeight,weylAct,basisWeight,e,a,s]
  rcases h with ⟨i,rfl⟩ | ⟨i,h⟩
  · exact aux i
  rw [← nn x,h,show weylAct w (negWeight (basisWeight i)) =
    negWeight (weylAct w (basisWeight i)) by
      funext j; simp only [weylAct,negWeight]; split <;> rfl,nn]
  exact (aux i).symm

lemma orbitIff (w : WeylCg g) (x : Weight g) :
    (P (weylAct w x) ∨ P (negWeight (weylAct w x))) ↔ (P x ∨ P (negWeight x)) := by
  let z : WeylCg g := ⟨fun i => w.signs (w.perm i),w.invPerm,w.perm,w.right_inv,w.left_inv⟩
  have e : weylAct z (weylAct w x) = x := by
    funext j
    simp only [weylAct,z,w.left_inv]
    split <;> simp
  exact ⟨fun h => by simpa only [e] using orbit z _ h, orbit w x⟩

lemma za (x : Weight g) : addWeight (zeroWeight g) x = x := by
  funext i; simp [addWeight, zeroWeight]

lemma mc (i j : Fin g) (h : i.val ≤ j.val) :
    InMPosCone (subWeight (basisWeight i) (basisWeight j)) := by
  rcases h.eq_or_lt with e | e
  · rw [Fin.ext e, show subWeight (basisWeight j) (basisWeight j) = zeroWeight g by
      funext t; simp [subWeight,zeroWeight]]
    exact .zero
  have a : IsLeviPosRoot (subWeight (basisWeight i) (basisWeight j)) := ⟨i,j,e,rfl⟩
  simpa only [za] using InMPosCone.add .zero a

lemma domD (h : IsMDominant u) : IsMDominant (dualWeight u) := by
  intro i j hij
  exact neg_le_neg (h (revFin j) (revFin i) (by simp only [revFin]; omega))

lemma standard (hg : 1 ≤ g) :
    let e1 : Weight g := basisWeight ⟨0,hg⟩
    IsGDominant e1 ∧ ∃ (W : GWeightModule g e1) (D : LeviDecomposition W),
      D.constituents.length = 2 ∧ constituentCount D.constituents e1 = 1 ∧
      constituentCount D.constituents (dualWeight e1) = 1 := by
  classical
  let f : Fin g := ⟨0,hg⟩
  let x := basisWeight f
  have dom : IsGDominant x := by
    constructor
    · intro i j h
      have e : j ≠ f := by unfold f; intro a; subst j; simp at h
      simp [x,basisWeight,e]
      split <;> omega
    · intro i; simp [x,basisWeight]; split <;> omega
  let m : Weight g → Nat := fun y => if P y then 1 else 0
  let n : Weight g → Nat := fun y => m (negWeight y)
  have val (y : Weight g) : m y + n y = if P y ∨ P (negWeight y) then 1 else 0 := by
    by_cases h : P y
    · simp [n,m,h,exclusive h]
    simp [n,m,h]
  have px : P x := ⟨f,rfl⟩
  have dx : negWeight (dualWeight x) = basisWeight (revFin f) := by
    funext i
    simp [negWeight,dualWeight,x,basisWeight,re]
  have sup (y : Weight g) (h : 0 < m y) : InMPosCone (subWeight x y) := by
    have p : P y := by by_contra e; simp [m,e] at h
    obtain ⟨j,rfl⟩ := p
    exact mc f j (Nat.zero_le _)
  let A : MConstituent g := ⟨x,dom.1,m,by simp [m,px],sup⟩
  have sup' (y : Weight g) (h : 0 < n y) : InMPosCone (subWeight (dualWeight x) y) := by
    have p : P (negWeight y) := by by_contra e; simp [n,m,e] at h
    obtain ⟨j,hj⟩ := p
    rw [show subWeight (dualWeight x) y = subWeight (basisWeight j) (basisWeight (revFin f)) by
      rw [← hj, ← dx]; funext t; simp only [subWeight,negWeight]; omega]
    exact mc _ _ (by simp only [revFin,f]; omega)
  let B : MConstituent g := ⟨dualWeight x,domD dom.1,n,by
    have p : P (negWeight (dualWeight x)) := ⟨_,dx⟩
    simp [n,m,p],sup'⟩
  have support (y : Weight g) (h : 0 < m y + n y) : InGPosCone (subWeight x y) := by
    rw [val] at h
    split at h
    next p =>
      rcases p with p | ⟨j,hj⟩
      · have inc {z : Weight g} (c : InMPosCone z) : InGPosCone z := by
          induction c with
          | zero => exact .zero
          | add _ ha ih => exact .add ih (.inl ha)
        exact inc (sup y (by simp [m,p]))
      have a : IsSiegelPosRoot (subWeight x y) := by
        refine ⟨f,j,Nat.zero_le _,?_⟩
        rw [← hj]
        funext t; simp [subWeight,addWeight,x,negWeight,sub_eq_add_neg]
      simpa only [za] using InGPosCone.add .zero (.inr a)
    omega
  let W : GWeightModule g x := ⟨fun y => m y + n y, by simp [val,px],support,
    fun w y => by simp only [val,orbitIff]⟩
  let D : LeviDecomposition W := ⟨[A,B],fun y => by
    change m y + n y = m y + (n y + 0)
    simp⟩
  exact ⟨dom,W,D,rfl,counts W D⟩

lemma two (cs : List (MConstituent g)) (a : constituentCount cs k = 1)
    (b : constituentCount cs (dualWeight k) = 1) (e : dualWeight k ≠ k) :
    2 ≤ cs.length := by
  match cs with
  | [] => simp [constituentCount] at a
  | [c] =>
    simp [constituentCount,eqb] at a b
    exact (e (b.symm.trans a)).elim
  | _ :: _ :: _ => simp

end OMA.Aux_mo_344744

open OMA.S_mo_344744 OMA.Aux_mo_344744

theorem OMA.solution : type_of% @OMA.S_mo_344744.main := by
  refine ⟨?_,fun _ hg => standard hg⟩
  intro g k h
  refine ⟨h.1,domD h.1,⟨rel g,rfl,?_,?_⟩,?_⟩
  · intro x
    change IsLeviPosRoot (dualWeight x) ↔ _
    exact ⟨fun a => by simpa only [dd] using dr a, dr⟩
  · intro x
    change IsSiegelPosRoot (dualWeight x) ↔ _
    exact ⟨fun a => by change IsSiegelPosRoot (fun i => -x i); simpa only [dualWeight,rr] using sr a, fun a => sr a⟩
  intro V D
  obtain ⟨a,b⟩ := counts V D
  refine ⟨a,b,fun _ => above V,?_,bounds V,?_,?_⟩
  · intro x hx
    rw [← vd V, show dualWeight (addWeight (dualWeight k) x) =
        addWeight k (dualWeight x) by
          funext i; simp only [dualWeight,addWeight,rr]; omega]
    exact above V (dr hx)
  · exact V.weyl_inv ⟨fun _ => false,id,id,fun _ => rfl,fun _ => rfl⟩
  · intro ne
    have e : dualWeight k ≠ k := by
      intro eq
      apply ne
      funext i
      have t := congrFun eq i
      change -k (revFin i) = k i at t
      change k i = 0
      have := h.2 i
      have := h.2 (revFin i)
      omega
    exact ⟨e,two _ a b e⟩
