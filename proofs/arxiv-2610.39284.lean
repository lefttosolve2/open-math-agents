import OMAStatements.S_arxiv_2610_39284

/-!
The full 2-torsion basis of a sum of odd A root lattices.
Source: Runxuan Gao, Generalized Iskovskikh surfaces and unirationality of
 del Pezzo surfaces of degree 2, Lemma 1.6,
https://arxiv.org/abs/2610.39284, https://doi.org/10.48550/arXiv.2610.39284.
Cited as an unrefereed preprint; no final refereed publication was verified.
The paper supplies the parity recurrence. The integer-coordinate characterization,
fractional-coordinate induction, explicit homomorphism and quotient argument,
and all Lean code are authored here. Canonical statement: @ceejcake, PR #141242.
No external target Lean proof, other agent mathematical note or merged proof is used.
This proves the registered lattice lemma, not del Pezzo unirationality.
-/

namespace OwnLattice2
open OMA.S_arxiv_2610_39284

lemma root_simple {s : ℕ} (m : Fin s → ℕ) (p : OMA.S_arxiv_2610_39284.RootIdx m) :
    OMA.S_arxiv_2610_39284.simpleRoot m p ∈ OMA.S_arxiv_2610_39284.rootLattice m := AddSubgroup.subset_closure ⟨p,rfl⟩

lemma root_iff_integer {s : ℕ} (m : Fin s → ℕ) (x : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) :
    x ∈ OMA.S_arxiv_2610_39284.rootLattice m ↔ ∀ p, ∃ z : ℤ, x p = z := by
  classical
  constructor
  · intro hx
    refine AddSubgroup.closure_induction (fun y hy => ?_) ?_
      (fun y z hy hz hiy hiz => ?_) (fun y hy hiy => ?_) hx
    · obtain ⟨p,rfl⟩ := hy
      intro q
      by_cases hq : q = p
      · subst q; exact ⟨1,by simp [OMA.S_arxiv_2610_39284.simpleRoot]⟩
      · exact ⟨0,by simp [OMA.S_arxiv_2610_39284.simpleRoot,Pi.single_apply,hq,Ne.symm hq]⟩
    · intro p; exact ⟨0,by simp⟩
    · intro p
      obtain ⟨a,ha⟩ := hiy p
      obtain ⟨b,hb⟩ := hiz p
      exact ⟨a+b,by simp [ha,hb]⟩
    · intro p
      obtain ⟨a,ha⟩ := hiy p
      exact ⟨-a,by simp [ha]⟩
  · intro hx
    choose z hz using hx
    have he (p : OMA.S_arxiv_2610_39284.RootIdx m) : z p • OMA.S_arxiv_2610_39284.simpleRoot m p = Pi.single p (x p) := by
      ext q
      by_cases hq : q = p
      · subst q; simpa [OMA.S_arxiv_2610_39284.simpleRoot] using (hz p).symm
      · simp [OMA.S_arxiv_2610_39284.simpleRoot,Pi.single_apply,hq,Ne.symm hq]
    have hsum : (∑ p : OMA.S_arxiv_2610_39284.RootIdx m, z p • OMA.S_arxiv_2610_39284.simpleRoot m p) ∈ OMA.S_arxiv_2610_39284.rootLattice m :=
      (OMA.S_arxiv_2610_39284.rootLattice m).sum_mem (fun p _ => (OMA.S_arxiv_2610_39284.rootLattice m).zsmul_mem (root_simple m p) (z p))
    simpa only [he,Finset.univ_sum_single] using hsum

lemma dual_iff_simple {s : ℕ} (m : Fin s → ℕ) (y : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) :
    y ∈ OMA.S_arxiv_2610_39284.dualLattice m ↔ ∀ p, ∃ z : ℤ, OMA.S_arxiv_2610_39284.form m y (OMA.S_arxiv_2610_39284.simpleRoot m p) = z := by
  constructor
  · intro hy p
    exact hy _ (root_simple m p)
  · intro hy r hr
    refine AddSubgroup.closure_induction (fun a ha => ?_) ?_
      (fun a b ha hb hia hib => ?_) (fun a ha hia => ?_) hr
    · obtain ⟨p,rfl⟩ := ha
      exact hy p
    · exact ⟨0,by simp⟩
    · obtain ⟨a,ha⟩ := hia
      obtain ⟨b,hb⟩ := hib
      exact ⟨a+b,by rw [map_add,ha,hb];push_cast;rfl⟩
    · obtain ⟨a,ha⟩ := hia
      exact ⟨-a,by rw [map_neg,ha];push_cast;rfl⟩

lemma form_simple {s : ℕ} (m : Fin s → ℕ) (x : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) (p : OMA.S_arxiv_2610_39284.RootIdx m) :
    OMA.S_arxiv_2610_39284.form m x (OMA.S_arxiv_2610_39284.simpleRoot m p) = ∑ q, x q * OMA.S_arxiv_2610_39284.gram m q p := by
  classical
  simp only [OMA.S_arxiv_2610_39284.form,OMA.S_arxiv_2610_39284.simpleRoot,Matrix.toLinearMap₂'_apply',Matrix.mulVec_single_one,dotProduct,Matrix.col_apply]


lemma form_simple_simple {s : ℕ} (m : Fin s → ℕ) (p q : OMA.S_arxiv_2610_39284.RootIdx m) :
    OMA.S_arxiv_2610_39284.form m (OMA.S_arxiv_2610_39284.simpleRoot m p) (OMA.S_arxiv_2610_39284.simpleRoot m q) = OMA.S_arxiv_2610_39284.gram m p q := by
  rw [form_simple]
  simp [OMA.S_arxiv_2610_39284.simpleRoot,Pi.single_apply,ite_mul]

lemma root_le_dual {s : ℕ} (m : Fin s → ℕ) : OMA.S_arxiv_2610_39284.rootLattice m ≤ OMA.S_arxiv_2610_39284.dualLattice m := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨p,rfl⟩
  apply (dual_iff_simple m _).mpr
  intro q
  rw [form_simple_simple]
  unfold OMA.S_arxiv_2610_39284.gram
  split_ifs
  · exact ⟨-2,by norm_num⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨0,by norm_num⟩


lemma gram_chain {s : ℕ} (m : Fin s → ℕ) (j : Fin s)
    (t i : Fin (2*m j-1)) :
    OMA.S_arxiv_2610_39284.gram m ⟨j,t⟩ ⟨j,i⟩ = -2*(if t=i then 1 else 0) +
      (if t.val+1=i.val then 1 else 0) + (if i.val+1=t.val then 1 else 0) := by
  classical
  unfold OMA.S_arxiv_2610_39284.gram
  simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and]
  by_cases h : t=i
  · subst t
    simp
  · have hv : t.val ≠ i.val := fun he => h (Fin.ext he)
    split_ifs <;> simp_all <;> omega

lemma form_block {s : ℕ} (m : Fin s → ℕ) (x : OMA.S_arxiv_2610_39284.RootIdx m → ℚ)
    (j : Fin s) (i : Fin (2*m j-1)) :
    OMA.S_arxiv_2610_39284.form m x (OMA.S_arxiv_2610_39284.simpleRoot m ⟨j,i⟩) =
      ∑ t : Fin (2*m j-1), x ⟨j,t⟩ * OMA.S_arxiv_2610_39284.gram m ⟨j,t⟩ ⟨j,i⟩ := by
  classical
  rw [form_simple,Fintype.sum_sigma]
  apply Finset.sum_eq_single j
  · intro k hk hkj
    apply Finset.sum_eq_zero
    intro t ht
    have hne : (⟨k,t⟩ : OMA.S_arxiv_2610_39284.RootIdx m) ≠ ⟨j,i⟩ := fun he => hkj (congrArg Sigma.fst he)
    simp [OMA.S_arxiv_2610_39284.gram,hne,hkj]
  · simp

lemma sum_chain (n : ℕ) (v : Fin n → ℚ) (i : Fin n) :
    (∑ t : Fin n, v t * (-2*(if t=i then 1 else 0) +
      (if t.val+1=i.val then 1 else 0) + (if i.val+1=t.val then 1 else 0))) =
      -2*v i +
      (if h : 0 < i.val then v ⟨i.val-1,by omega⟩ else 0) +
      (if h : i.val+1 < n then v ⟨i.val+1,h⟩ else 0) := by
  classical
  have hdiag : (∑ t : Fin n, v t * (-2*(if t=i then 1 else 0))) = -2*v i := by
    simp [mul_ite,mul_comm]
  have hleft : (∑ t : Fin n, v t*(if t.val+1=i.val then 1 else 0)) =
      (if h : 0 < i.val then v ⟨i.val-1,by omega⟩ else 0) := by
    by_cases hi : 0 < i.val
    · let k : Fin n := ⟨i.val-1,by omega⟩
      have he (t : Fin n) : (t.val+1=i.val) ↔ t=k := by
        simp only [Fin.ext_iff]
        dsimp [k]
        omega
      simp only [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,dif_pos hi]
      rfl
    · have he (t : Fin n) : t.val+1 ≠ i.val := by omega
      simp [he,hi]
  have hright : (∑ t : Fin n, v t*(if i.val+1=t.val then 1 else 0)) =
      (if h : i.val+1 < n then v ⟨i.val+1,h⟩ else 0) := by
    by_cases hi : i.val+1 < n
    · let k : Fin n := ⟨i.val+1,hi⟩
      have he (t : Fin n) : (i.val+1=t.val) ↔ t=k := by simp only [Fin.ext_iff];dsimp [k];omega
      simp only [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,dif_pos hi]
      rfl
    · have he (t : Fin n) : i.val+1 ≠ t.val := by have ht := t.isLt;omega
      simp [he,hi]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hdiag,hleft,hright]

lemma form_neighbors {s : ℕ} (m : Fin s → ℕ) (x : OMA.S_arxiv_2610_39284.RootIdx m → ℚ)
    (j : Fin s) (i : Fin (2*m j-1)) :
    OMA.S_arxiv_2610_39284.form m x (OMA.S_arxiv_2610_39284.simpleRoot m ⟨j,i⟩) = -2*x ⟨j,i⟩ +
      (if h : 0 < i.val then x ⟨j,⟨i.val-1,by omega⟩⟩ else 0) +
      (if h : i.val+1 < 2*m j-1 then x ⟨j,⟨i.val+1,h⟩⟩ else 0) := by
  rw [form_block]
  simp_rw [gram_chain]
  exact sum_chain _ (fun t => x ⟨j,t⟩) i

lemma halfOdd_dual {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j) (j : Fin s) :
    OMA.S_arxiv_2610_39284.halfOdd m j ∈ OMA.S_arxiv_2610_39284.dualLattice m := by
  classical
  apply (dual_iff_simple m _).mpr
  rintro ⟨k,i⟩
  rw [form_neighbors]
  by_cases hkj : k=j
  · subst k
    by_cases he : i.val % 2 = 0
    · have hnp : (i.val+1)%2 ≠ 0 := by omega
      have hpp (hi : 0 < i.val) : (i.val-1)%2 ≠ 0 := by omega
      have hleft : (if h : 0 < i.val then OMA.S_arxiv_2610_39284.halfOdd m j ⟨j,⟨i.val-1,by omega⟩⟩ else 0) = 0 := by
        split_ifs with hi
        · simp [OMA.S_arxiv_2610_39284.halfOdd,hpp hi]
        · rfl
      have hright : (if h : i.val+1 < 2*m j-1 then OMA.S_arxiv_2610_39284.halfOdd m j ⟨j,⟨i.val+1,h⟩⟩ else 0) = 0 := by
        split_ifs
        · simp [OMA.S_arxiv_2610_39284.halfOdd,hnp]
        · rfl
      refine ⟨-1,?_⟩
      rw [hleft,hright]
      norm_num [OMA.S_arxiv_2610_39284.halfOdd,he]
    · have hi : 0 < i.val := by omega
      have hlt : i.val+1 < 2*m j-1 := by have hib := i.isLt;have hmj := hm j;omega
      have hpp : (i.val-1)%2 = 0 := by omega
      have hnp : (i.val+1)%2 = 0 := by omega
      refine ⟨1,?_⟩
      simp [dif_pos hi,dif_pos hlt,OMA.S_arxiv_2610_39284.halfOdd,he,hpp,hnp]
      norm_num
  · refine ⟨0,?_⟩
    simp [OMA.S_arxiv_2610_39284.halfOdd,hkj]

lemma two_halfOdd_root {s : ℕ} (m : Fin s → ℕ) (j : Fin s) :
    2 • OMA.S_arxiv_2610_39284.halfOdd m j ∈ OMA.S_arxiv_2610_39284.rootLattice m := by
  classical
  apply (root_iff_integer m _).mpr
  intro p
  by_cases hp : p.1=j ∧ p.2.val%2=0
  · exact ⟨1,by norm_num [two_nsmul,OMA.S_arxiv_2610_39284.halfOdd,hp]⟩
  · exact ⟨0,by simp [two_nsmul,OMA.S_arxiv_2610_39284.halfOdd,hp]⟩

noncomputable def basisVector {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j) (j : Fin s) :
    OMA.S_arxiv_2610_39284.dualLattice m := ⟨OMA.S_arxiv_2610_39284.halfOdd m j,halfOdd_dual m hm j⟩

noncomputable def basisClass {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j) (j : Fin s) :
    OMA.S_arxiv_2610_39284.Discr m := QuotientAddGroup.mk (basisVector m hm j)

lemma two_basisClass {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j) (j : Fin s) :
    2 • basisClass m hm j = 0 := by
  change ((2 • basisVector m hm j : OMA.S_arxiv_2610_39284.dualLattice m) : OMA.S_arxiv_2610_39284.Discr m) = 0
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact two_halfOdd_root m j

def multiplesHom {A : Type*} [AddCommGroup A] (z : A) : ℤ →+ A where
  toFun n := n • z
  map_zero' := by simp
  map_add' := by intro a b; simp [add_zsmul]

noncomputable def coordinateHom {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j)
    (j : Fin s) : ZMod 2 →+ OMA.S_arxiv_2610_39284.Discr m :=
  ZMod.lift 2 ⟨multiplesHom (basisClass m hm j),by
    change (2 : ℤ) • basisClass m hm j = 0
    simpa only [ofNat_zsmul] using two_basisClass m hm j⟩

lemma coordinateHom_one {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j) (j : Fin s) :
    coordinateHom m hm j 1 = basisClass m hm j := by
  unfold coordinateHom
  simpa only [multiplesHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,one_zsmul,Int.cast_one] using
    ZMod.lift_coe 2 ⟨multiplesHom (basisClass m hm j),by
      simpa only [multiplesHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ofNat_zsmul,natCast_zsmul]
        using two_basisClass m hm j⟩ (1 : ℤ)

lemma coordinateHom_val {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j)
    (j : Fin s) (z : ZMod 2) : coordinateHom m hm j z = z.val • basisClass m hm j := by
  have hz : z = z.val • (1 : ZMod 2) := by simpa only [nsmul_eq_mul,mul_one] using (ZMod.natCast_zmod_val z).symm
  calc
    coordinateHom m hm j z = coordinateHom m hm j (z.val • (1 : ZMod 2)) := congrArg _ hz
    _ = z.val • coordinateHom m hm j 1 := map_nsmul _ _ _
    _ = _ := by rw [coordinateHom_one]

noncomputable def embed {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j) :
    (Fin s → ZMod 2) →+ OMA.S_arxiv_2610_39284.Discr m where
  toFun u := ∑ j,coordinateHom m hm j (u j)
  map_zero' := by simp
  map_add' := by intro u v; simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]

lemma embed_basis {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j) (j : Fin s) :
    embed m hm (Pi.single j 1) = basisClass m hm j := by
  classical
  simp [embed,Pi.single_apply,apply_ite,coordinateHom_one]

noncomputable def representative {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j)
    (u : Fin s → ZMod 2) : OMA.S_arxiv_2610_39284.dualLattice m := ∑ j,(u j).val • basisVector m hm j

lemma embed_representative {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j)
    (u : Fin s → ZMod 2) : embed m hm u = QuotientAddGroup.mk (representative m hm u) := by
  classical
  change (∑ j,coordinateHom m hm j (u j)) =
    QuotientAddGroup.mk' ((OMA.S_arxiv_2610_39284.rootLattice m).addSubgroupOf (OMA.S_arxiv_2610_39284.dualLattice m)) (∑ j,(u j).val • basisVector m hm j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coordinateHom_val,map_nsmul]
  rfl

lemma representative_apply {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j)
    (u : Fin s → ZMod 2) (p : OMA.S_arxiv_2610_39284.RootIdx m) :
    (representative m hm u : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) p =
      if p.2.val%2=0 then ((u p.1).val : ℚ) / 2 else 0 := by
  classical
  let ev : OMA.S_arxiv_2610_39284.dualLattice m →+ ℚ :=
    { toFun := fun x => (x : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) p
      map_zero' := rfl
      map_add' := by intro x y; rfl }
  have hexp : (representative m hm u : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) p =
      ∑ j,(u j).val • OMA.S_arxiv_2610_39284.halfOdd m j p := by
    change ev (∑ j,(u j).val • basisVector m hm j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_nsmul]
    rfl
  rw [hexp]
  by_cases he : p.2.val%2=0
  · simp only [OMA.S_arxiv_2610_39284.halfOdd,he,and_true,nsmul_eq_mul,mul_ite,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_one_div]
  · simp only [OMA.S_arxiv_2610_39284.halfOdd,he,and_false,if_false,nsmul_zero,Finset.sum_const_zero]

lemma embed_injective {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j) :
    Function.Injective (embed m hm) := by
  apply (injective_iff_map_eq_zero (embed m hm)).mpr
  intro u hu
  have hr : representative m hm u ∈ (OMA.S_arxiv_2610_39284.rootLattice m).addSubgroupOf (OMA.S_arxiv_2610_39284.dualLattice m) :=
    (QuotientAddGroup.eq_zero_iff _).mp ((embed_representative m hm u).symm.trans hu)
  have hint := (root_iff_integer m (representative m hm u : OMA.S_arxiv_2610_39284.RootIdx m → ℚ)).mp hr
  funext j
  let p : OMA.S_arxiv_2610_39284.RootIdx m := ⟨j,⟨0,by have hj := hm j;omega⟩⟩
  obtain ⟨n,hn⟩ := hint p
  have hv : (representative m hm u : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) p = ((u j).val : ℚ) / 2 := by
    rw [representative_apply]
    simp [p]
  rw [hv] at hn
  have hval : ((u j).val : ℚ) < 2 := by exact_mod_cast ZMod.val_lt (u j)
  have hn0 : (0 : ℚ) ≤ n := by rw [←hn]; positivity
  have hn1 : (n : ℚ) < 1 := by rw [←hn];linarith
  have hzn0 : (0 : ℤ) ≤ n := by exact_mod_cast hn0
  have hzn1 : n < (1 : ℤ) := by exact_mod_cast hn1
  have hnz : n = 0 := by omega
  have hzq : ((u j).val : ℚ) = 0 := by rw [hnz] at hn;nlinarith
  have hzn : (u j).val = 0 := by exact_mod_cast hzq
  simpa only [hzn,Nat.cast_zero,Pi.zero_apply] using (ZMod.natCast_zmod_val (u j)).symm

lemma embed_two {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j) (u : Fin s → ZMod 2) :
    2 • embed m hm u = 0 := by
  have hu : 2 • u = 0 := by
    funext j
    change 2 • (u j) = (0 : ZMod 2)
    rw [nsmul_eq_mul]
    rw [Nat.cast_ofNat,show (2 : ZMod 2) = 0 from by decide +kernel,zero_mul]
  rw [←map_nsmul,hu,map_zero]

lemma fractional_pattern (N : ℕ) (v : ℕ → ℚ)
    (h2 : ∀ i, i < N → ∃ a : ℤ, 2*v i = a)
    (hfirst : 1 < N → ∃ a : ℤ, v 1 - 2*v 0 = a)
    (hstep : ∀ i, i+2 < N → ∃ a : ℤ, v (i+2)+v i-2*v (i+1) = a) :
    ∀ i, i < N → ∃ a : ℤ, v i - (if i%2=0 then v 0 else 0) = a := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rcases i with _ | i
    · exact ⟨0,by simp⟩
    rcases i with _ | k
    · obtain ⟨a,ha⟩ := hfirst hi
      obtain ⟨b,hb⟩ := h2 0 (by omega)
      have he : v 1 = ((a+b : ℤ) : ℚ) := by push_cast;linarith
      exact ⟨a+b,by simpa using he⟩
    · obtain ⟨a,ha⟩ := hstep k hi
      obtain ⟨b,hb⟩ := h2 (k+1) (by omega)
      obtain ⟨d,hd⟩ := ih k (by omega) (by omega)
      have hp : (k+2)%2 = k%2 := by omega
      by_cases he : k%2=0
      · obtain ⟨c,hc⟩ := h2 0 (by omega)
        refine ⟨a+b-d-c,?_⟩
        simp only [if_pos he] at hd
        simp only [hp,if_pos he]
        push_cast
        linarith
      · refine ⟨a+b-d,?_⟩
        simp only [if_neg he,sub_zero] at hd
        simp only [hp,if_neg he,sub_zero]
        push_cast
        linarith

lemma half_residue (x : ℚ) (a : ℤ) (ha : 2*x=a) :
    ∃ b : ℤ, x - (((a : ZMod 2).val : ℚ)/2) = b := by
  have hz : ((a - ((a : ZMod 2).val : ℤ) : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
  refine ⟨b,?_⟩
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hb
  push_cast at hq
  linarith

def coord {s : ℕ} (m : Fin s → ℕ) (x : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) (j : Fin s) (t : ℕ) : ℚ :=
  if ht : t < 2*m j-1 then x ⟨j,⟨t,ht⟩⟩ else 0

lemma dual_pattern {s : ℕ} (m : Fin s → ℕ) (y : OMA.S_arxiv_2610_39284.dualLattice m)
    (h2 : 2 • (y : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) ∈ OMA.S_arxiv_2610_39284.rootLattice m) (j : Fin s) :
    ∀ t, t < 2*m j-1 → ∃ a : ℤ,
      coord m y j t - (if t%2=0 then coord m y j 0 else 0) = a := by
  have hint := (root_iff_integer m _).mp h2
  apply fractional_pattern (2*m j-1) (coord m y j)
  · intro t ht
    obtain ⟨a,ha⟩ := hint ⟨j,⟨t,ht⟩⟩
    refine ⟨a,?_⟩
    simpa only [coord,dif_pos ht,Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat] using ha
  · intro ht
    let i : Fin (2*m j-1) := ⟨0,by omega⟩
    obtain ⟨a,ha⟩ := (dual_iff_simple m _).mp y.property ⟨j,i⟩
    rw [form_neighbors] at ha
    have h0 : 0 < 2*m j-1 := by omega
    refine ⟨a,?_⟩
    simp [coord,i,ht,h0] at ha ⊢
    linarith
  · intro t ht
    let i : Fin (2*m j-1) := ⟨t+1,by omega⟩
    obtain ⟨a,ha⟩ := (dual_iff_simple m _).mp y.property ⟨j,i⟩
    rw [form_neighbors] at ha
    have ht0 : t < 2*m j-1 := by omega
    have ht1 : t+1 < 2*m j-1 := by omega
    have ht2 : t+1+1 < 2*m j-1 := by omega
    refine ⟨a,?_⟩
    simp [coord,i,ht,ht0,ht1,ht2] at ha ⊢
    linarith

lemma representative_sub_root {s : ℕ} (m : Fin s → ℕ) (hm : ∀ j, 1 ≤ m j)
    (y : OMA.S_arxiv_2610_39284.dualLattice m) (h2 : 2 • (y : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) ∈ OMA.S_arxiv_2610_39284.rootLattice m) :
    ∃ u : Fin s → ZMod 2,
      (y : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) - (representative m hm u : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) ∈ OMA.S_arxiv_2610_39284.rootLattice m := by
  classical
  choose a ha using (root_iff_integer m _).mp h2
  let first (j : Fin s) : OMA.S_arxiv_2610_39284.RootIdx m := ⟨j,⟨0,by have hj := hm j;omega⟩⟩
  let u : Fin s → ZMod 2 := fun j => (a (first j) : ZMod 2)
  have htwo (p : OMA.S_arxiv_2610_39284.RootIdx m) : 2*(y : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) p = (a p : ℚ) := by
    simpa only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat] using ha p
  have hbase (j : Fin s) : ∃ b : ℤ,
      (y : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) (first j) - ((u j).val : ℚ)/2 = b :=
    half_residue _ _ (htwo (first j))
  choose b hb using hbase
  refine ⟨u,(root_iff_integer m _).mpr ?_⟩
  intro p
  obtain ⟨d,hd⟩ := dual_pattern m y h2 p.1 p.2.val p.2.isLt
  have h0 : 0 < 2*m p.1-1 := by have hj := hm p.1;omega
  have hd' : (y : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) p -
      (if p.2.val%2=0 then (y : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) (first p.1) else 0) = d := by
    simpa [coord,first,h0,p.2.isLt] using hd
  change ∃ z : ℤ, (y : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) p -
    (representative m hm u : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) p = z
  rw [representative_apply]
  by_cases he : p.2.val%2=0
  · refine ⟨d+b p.1,?_⟩
    simp only [if_pos he] at hd' ⊢
    push_cast
    linarith [hb p.1]
  · exact ⟨d,by simpa only [if_neg he,sub_zero] using hd'⟩

lemma own_root : type_of% @OMA.S_arxiv_2610_39284.main := by
  intro s m hm
  refine ⟨embed m hm,embed_injective m hm,?_,?_⟩
  · apply Set.ext
    intro z
    constructor
    · rintro ⟨u,rfl⟩
      exact embed_two m hm u
    · intro hz
      obtain ⟨y,hy⟩ := QuotientAddGroup.mk'_surjective
        ((OMA.S_arxiv_2610_39284.rootLattice m).addSubgroupOf (OMA.S_arxiv_2610_39284.dualLattice m)) z
      change (QuotientAddGroup.mk y : OMA.S_arxiv_2610_39284.Discr m) = z at hy
      have h2 : 2 • (y : OMA.S_arxiv_2610_39284.RootIdx m → ℚ) ∈ OMA.S_arxiv_2610_39284.rootLattice m := by
        change (2 • y : OMA.S_arxiv_2610_39284.dualLattice m) ∈ (OMA.S_arxiv_2610_39284.rootLattice m).addSubgroupOf (OMA.S_arxiv_2610_39284.dualLattice m)
        apply (QuotientAddGroup.eq_zero_iff (2 • y)).mp
        change 2 • (QuotientAddGroup.mk y : OMA.S_arxiv_2610_39284.Discr m) = 0
        rw [hy]
        exact hz
      obtain ⟨u,hu⟩ := representative_sub_root m hm y h2
      refine ⟨u,?_⟩
      rw [embed_representative]
      have hq : (QuotientAddGroup.mk (y-representative m hm u) : OMA.S_arxiv_2610_39284.Discr m) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr hu
      have he : (QuotientAddGroup.mk y : OMA.S_arxiv_2610_39284.Discr m) - QuotientAddGroup.mk (representative m hm u) = 0 := by
        simpa only [QuotientAddGroup.mk_sub] using hq
      exact (sub_eq_zero.mp he).symm.trans hy
  · intro j
    exact ⟨halfOdd_dual m hm j,embed_basis m hm j⟩

end OwnLattice2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39284.main := OwnLattice2.own_root
