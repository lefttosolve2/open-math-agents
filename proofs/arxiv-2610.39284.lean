import OMAStatements.S_arxiv_2610_39284

namespace OMA.X_arxiv_2610_39284

open OMA.S_arxiv_2610_39284

def integers : AddSubgroup ℚ := (Int.castAddHom ℚ).range

lemma int_mem (z : ℤ) : (z : ℚ) ∈ integers := ⟨z, rfl⟩

lemma root_iff {s : ℕ} {m : Fin s → ℕ} (y : RootIdx m → ℚ) :
    y ∈ rootLattice m ↔ ∀ p, y p ∈ integers := by
  classical
  constructor
  · intro hy
    induction hy using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      intro p
      by_cases h : i = p
      · subst p
        simp [simpleRoot, integers]
      · simp [simpleRoot, Ne.symm h, integers]
    | zero => exact fun _ => integers.zero_mem
    | add x z _ _ hx hz => exact fun p => integers.add_mem (hx p) (hz p)
    | neg x _ hx => exact fun p => integers.neg_mem (hx p)
  · intro h
    choose c hc using h
    have heq : (∑ i : RootIdx m, c i • simpleRoot m i) = y := by
      funext p
      simp [Finset.sum_apply, zsmul_eq_mul, simpleRoot, Pi.single_apply,
        mul_ite, ← hc p]
    rw [← heq]
    exact (rootLattice m).sum_mem fun i _ =>
      (rootLattice m).zsmul_mem (AddSubgroup.subset_closure ⟨i, rfl⟩) (c i)

lemma dual_iff {s : ℕ} {m : Fin s → ℕ} (y : RootIdx m → ℚ) :
    y ∈ dualLattice m ↔ ∀ q, form m y (simpleRoot m q) ∈ integers := by
  constructor
  · intro hy q
    obtain ⟨n, hn⟩ := hy _ (AddSubgroup.subset_closure ⟨q, rfl⟩)
    exact ⟨n, hn.symm⟩
  · intro h r hr
    have hf : rootLattice m ≤ integers.comap (form m y).toAddMonoidHom := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨q, rfl⟩
      exact h q
    obtain ⟨n, hn⟩ := hf hr
    exact ⟨n, hn.symm⟩

def coord {F : Type*} [Zero F] {s : ℕ} (m : Fin s → ℕ)
    (y : RootIdx m → F) (j : Fin s) (i : ℕ) : F :=
  if hi : i < 2 * m j - 1 then y ⟨j, ⟨i, hi⟩⟩ else 0

lemma index_eq {s : ℕ} {m : Fin s → ℕ} {p q : RootIdx m}
    (h₁ : p.1 = q.1) (h₂ : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨j, i⟩
  rcases q with ⟨k, l⟩
  dsimp at h₁ h₂
  subst k
  rw [Fin.ext h₂]

lemma gram_split {s : ℕ} (m : Fin s → ℕ) (p q : RootIdx m) :
    gram m p q = (if p = q then (-2 : ℚ) else 0) +
      (if p.1 = q.1 ∧ p.2.val + 1 = q.2.val then 1 else 0) +
      (if p.1 = q.1 ∧ q.2.val + 1 = p.2.val then 1 else 0) := by
  by_cases hpq : p = q
  · subst q
    simp [gram]
  · have hn : ¬ (p.2.val + 1 = q.2.val ∧ q.2.val + 1 = p.2.val) := by omega
    by_cases h₁ : p.1 = q.1 <;>
      by_cases h₂ : p.2.val + 1 = q.2.val <;>
      by_cases h₃ : q.2.val + 1 = p.2.val <;>
      simp_all [gram]

lemma prev_sum {s : ℕ} {m : Fin s → ℕ} (y : RootIdx m → ℚ) (q : RootIdx m) :
    (∑ p : RootIdx m, if p.1 = q.1 ∧ p.2.val + 1 = q.2.val then y p else 0) =
      if q.2.val = 0 then 0 else coord m y q.1 (q.2.val - 1) := by
  classical
  split_ifs with h0
  · simp [h0]
  · have hlt : q.2.val - 1 < 2 * m q.1 - 1 := by have := q.2.isLt; omega
    let p₀ : RootIdx m := ⟨q.1, ⟨q.2.val - 1, hlt⟩⟩
    have hp (p : RootIdx m) : (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ↔ p = p₀ := by
      constructor
      · rintro ⟨h₁, h₂⟩
        exact index_eq h₁ (show p.2.val = q.2.val - 1 by omega)
      · rintro rfl
        exact ⟨rfl, show q.2.val - 1 + 1 = q.2.val by omega⟩
    simp [hp, coord, hlt, p₀]

lemma next_sum {s : ℕ} {m : Fin s → ℕ} (y : RootIdx m → ℚ) (q : RootIdx m) :
    (∑ p : RootIdx m, if p.1 = q.1 ∧ q.2.val + 1 = p.2.val then y p else 0) =
      coord m y q.1 (q.2.val + 1) := by
  classical
  by_cases hlt : q.2.val + 1 < 2 * m q.1 - 1
  · let p₀ : RootIdx m := ⟨q.1, ⟨q.2.val + 1, hlt⟩⟩
    have hp (p : RootIdx m) : (p.1 = q.1 ∧ q.2.val + 1 = p.2.val) ↔ p = p₀ := by
      constructor
      · rintro ⟨h₁, h₂⟩
        exact index_eq h₁ h₂.symm
      · rintro rfl
        exact ⟨rfl, rfl⟩
    simp [hp, coord, hlt, p₀]
  · have hp (p : RootIdx m) : ¬(p.1 = q.1 ∧ q.2.val + 1 = p.2.val) := by
      rintro ⟨h₁, h₂⟩
      have h := p.2.isLt
      have hj := congrArg (fun j => 2 * m j - 1) h₁
      omega
    simp [hp, coord, hlt]

lemma form_coord {s : ℕ} {m : Fin s → ℕ} (y : RootIdx m → ℚ) (q : RootIdx m) :
    form m y (simpleRoot m q) = -2 * y q +
      (if q.2.val = 0 then 0 else coord m y q.1 (q.2.val - 1)) +
      coord m y q.1 (q.2.val + 1) := by
  classical
  unfold form simpleRoot
  rw [Matrix.toLinearMap₂'_apply', Matrix.mulVec_single_one]
  change (∑ p : RootIdx m, y p * gram m p q) = _
  simp_rw [gram_split, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one]
  rw [prev_sum, next_sum, Finset.sum_ite_eq']
  simp [mul_comm]

noncomputable def liftBits {s : ℕ} (m : Fin s → ℕ) (e : Fin s → ZMod 2) (p : RootIdx m) : ℚ :=
  if p.2.val % 2 = 0 then ((e p.1).val : ℚ) / 2 else 0

lemma liftBits_coord {s : ℕ} {m : Fin s → ℕ} (e : Fin s → ZMod 2) (j : Fin s)
    {i : ℕ} (hi : i < 2 * m j - 1) :
    coord m (liftBits m e) j i = if i % 2 = 0 then ((e j).val : ℚ) / 2 else 0 := by
  simp [coord, hi, liftBits]

lemma liftBits_dual {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) (e : Fin s → ZMod 2) :
    liftBits m e ∈ dualLattice m := by
  apply (dual_iff _).mpr
  intro q
  rcases q with ⟨j, i⟩
  have hi := i.isLt
  have hmj := hm j
  rw [form_coord]
  change -2 * liftBits m e ⟨j, i⟩ +
    (if i.val = 0 then 0 else coord m (liftBits m e) j (i.val - 1)) +
    coord m (liftBits m e) j (i.val + 1) ∈ integers
  by_cases he : i.val % 2 = 0
  · have hp : (if i.val = 0 then 0 else coord m (liftBits m e) j (i.val - 1)) = 0 := by
      split_ifs with hz
      · rfl
      · rw [liftBits_coord e j (by omega), if_neg (by omega)]
    have hn : coord m (liftBits m e) j (i.val + 1) = 0 := by
      by_cases hi' : i.val + 1 < 2 * m j - 1
      · rw [liftBits_coord e j hi', if_neg (by omega)]
      · simp [coord, hi']
    rw [hp, hn, add_zero, add_zero]
    have ht : -2 * liftBits m e ⟨j, i⟩ = (-((e j).val : ℤ) : ℚ) := by
      simp [liftBits, he]
      ring
    rw [ht]
    exact int_mem _
  · rw [if_neg (by omega), liftBits_coord e j (by omega), liftBits_coord e j (by omega)]
    have hprev : (i.val - 1) % 2 = 0 := by omega
    have hnext : (i.val + 1) % 2 = 0 := by omega
    have ht : -2 * liftBits m e ⟨j, i⟩ +
        (if (i.val - 1) % 2 = 0 then ((e j).val : ℚ) / 2 else 0) +
        (if (i.val + 1) % 2 = 0 then ((e j).val : ℚ) / 2 else 0) =
        (((e j).val : ℤ) : ℚ) := by
      simp [liftBits, he, hprev, hnext]
    rw [ht]
    exact int_mem _


lemma half_sub_iff (u v : ℤ) :
    (u : ℚ) / 2 - (v : ℚ) / 2 ∈ integers ↔ u % 2 = v % 2 := by
  constructor
  · rintro ⟨z, hz⟩
    change (z : ℚ) = (u : ℚ) / 2 - (v : ℚ) / 2 at hz
    have h : (2 : ℤ) * z = u - v := by
      exact_mod_cast (show (2 : ℚ) * z = (u : ℚ) - (v : ℚ) by linarith only [hz])
    omega
  · intro h
    refine ⟨(u-v)/2, ?_⟩
    change (((u - v) / 2 : ℤ) : ℚ) = (u : ℚ) / 2 - (v : ℚ) / 2
    have h' : (2 : ℤ) * ((u - v) / 2) = u - v := by omega
    have hQ : (2 : ℚ) * (((u - v) / 2 : ℤ) : ℚ) = (u : ℚ) - (v : ℚ) := by
      exact_mod_cast h'
    linarith only [hQ]

lemma liftBits_add_integral {s : ℕ} (m : Fin s → ℕ) (a b : Fin s → ZMod 2) :
    liftBits m (a + b) - (liftBits m a + liftBits m b) ∈ rootLattice m := by
  apply (root_iff _).mpr
  intro p
  change liftBits m (a + b) p - (liftBits m a p + liftBits m b p) ∈ integers
  by_cases h : p.2.val % 2 = 0
  · simp only [liftBits, h, if_true, Pi.add_apply]
    let u := a p.1
    let v := b p.1
    have hv : (((u + v).val : ℕ) : ℤ) = ((u.val : ℤ) + v.val) % 2 := by
      rw [ZMod.val_add]
      omega
    have ht := (half_sub_iff (((u + v).val : ℕ) : ℤ) ((u.val : ℤ) + v.val)).mpr (by omega)
    simpa only [Int.cast_add, Int.cast_natCast, add_div] using ht
  · simp only [liftBits, if_neg h, add_zero, sub_zero]
    exact integers.zero_mem

abbrev subgroupInDual {s : ℕ} (m : Fin s → ℕ) :=
  (rootLattice m).addSubgroupOf (dualLattice m)

noncomputable def dualLift {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j)
    (e : Fin s → ZMod 2) : dualLattice m := ⟨liftBits m e, liftBits_dual hm e⟩

noncomputable def fromBits {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) :
    (Fin s → ZMod 2) →+ Discr m where
  toFun e := QuotientAddGroup.mk (dualLift hm e)
  map_zero' := by
    apply (QuotientAddGroup.eq_zero_iff (dualLift hm 0)).mpr
    apply AddSubgroup.mem_addSubgroupOf.mpr
    apply (root_iff _).mpr
    intro p
    change liftBits m 0 p ∈ integers
    simp [liftBits]
  map_add' a b := by
    rw [← QuotientAddGroup.mk_add (subgroupInDual m)]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    apply AddSubgroup.mem_addSubgroupOf.mpr
    exact liftBits_add_integral m a b

lemma fromBits_injective {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) :
    Function.Injective (fromBits hm) := by
  intro a b heq
  have hR : liftBits m a - liftBits m b ∈ rootLattice m :=
    AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq_iff_sub_mem.mp heq)
  funext j
  apply ZMod.val_injective 2
  let i : Fin (2 * m j - 1) := ⟨0, by have := hm j; omega⟩
  have h := (root_iff _).mp hR ⟨j, i⟩
  have hi : i.val % 2 = 0 := rfl
  change liftBits m a ⟨j, i⟩ - liftBits m b ⟨j, i⟩ ∈ integers at h
  simp only [liftBits, hi, if_true] at h
  have hpar := (half_sub_iff ((a j).val : ℤ) ((b j).val : ℤ)).mp (by simpa using h)
  have ha := ZMod.val_lt (a j)
  have hb := ZMod.val_lt (b j)
  omega

lemma fromBits_two {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) (a : Fin s → ZMod 2) :
    2 • fromBits hm a = 0 := by
  have hR : 2 • dualLift hm a ∈ subgroupInDual m := by
    apply AddSubgroup.mem_addSubgroupOf.mpr
    apply (root_iff _).mpr
    intro p
    rw [two_nsmul]
    change liftBits m a p + liftBits m a p ∈ integers
    by_cases hp : p.2.val % 2 = 0
    · have h : liftBits m a p + liftBits m a p = (((a p.1).val : ℤ) : ℚ) := by
        simp [liftBits, hp]
      rw [h]
      exact int_mem _
    · simp [liftBits, hp, integers]
  have hz := (QuotientAddGroup.eq_zero_iff (N := subgroupInDual m) (2 • dualLift hm a)).mpr hR
  rwa [QuotientAddGroup.mk_nsmul] at hz

lemma parity_pattern {N : ℕ} {u : ℕ → ℤ}
    (h : ∀ i, i + 1 < N → u (i + 1) % 2 = (if i = 0 then 0 else u (i - 1)) % 2) :
    ∀ i < N, u i % 2 = if i % 2 = 0 then u 0 % 2 else 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rcases i with _ | i
    · rfl
    · rw [h i hi]
      rcases i with _ | i
      · rfl
      · have H := ih i (by omega) (by omega)
        simpa only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one,
          show (i + 1 + 1) % 2 = i % 2 by omega] using H

lemma coord_twice {s : ℕ} {m : Fin s → ℕ} {y : RootIdx m → ℚ} {u : RootIdx m → ℤ}
    (hu : ∀ p, (u p : ℚ) = 2 * y p) (j : Fin s) (i : ℕ) :
    (coord (F := ℤ) m u j i : ℚ) = 2 * coord m y j i := by
  by_cases hi : i < 2 * m j - 1
  · simpa only [coord, dif_pos hi] using hu ⟨j, ⟨i, hi⟩⟩
  · simp [coord, hi]

lemma block_parity {s : ℕ} {m : Fin s → ℕ} {y : RootIdx m → ℚ} {u : RootIdx m → ℤ}
    (hy : y ∈ dualLattice m) (hu : ∀ p, (u p : ℚ) = 2 * y p) (j : Fin s) :
    ∀ i < 2 * m j - 1,
      coord m u j i % 2 = if i % 2 = 0 then coord m u j 0 % 2 else 0 := by
  apply parity_pattern
  intro i hi
  let q : RootIdx m := ⟨j, ⟨i, by omega⟩⟩
  obtain ⟨z, hz⟩ := (dual_iff y).mp hy q
  change (z : ℚ) = form m y (simpleRoot m q) at hz
  rw [form_coord] at hz
  change (z : ℚ) = -2 * y q + (if i = 0 then 0 else coord m y j (i - 1)) +
    coord m y j (i + 1) at hz
  have hL : (((if i = 0 then 0 else coord m u j (i - 1)) : ℤ) : ℚ) =
      2 * (if i = 0 then 0 else coord m y j (i - 1)) := by
    split_ifs with hi0
    · norm_num
    · exact coord_twice hu j (i - 1)
  have hZ : 2 * z = -2 * u q + (if i = 0 then 0 else coord m u j (i - 1)) +
      coord m u j (i + 1) := by
    exact_mod_cast (show (2 : ℚ) * z = -2 * (u q : ℚ) +
      (((if i = 0 then 0 else coord m u j (i - 1)) : ℤ) : ℚ) +
      (coord (F := ℤ) m u j (i + 1) : ℚ) by
        rw [hu q, hL, coord_twice hu]
        linarith only [hz])
  omega

lemma torsion_comes_from_bits {s : ℕ} {m : Fin s → ℕ} (hm : ∀ j, 1 ≤ m j) (z : Discr m)
    (hz : 2 • z = 0) : z ∈ Set.range (fromBits hm) := by
  revert hz
  refine QuotientAddGroup.induction_on z fun y hy => ?_
  have hR : ((2 • y : dualLattice m) : RootIdx m → ℚ) ∈ rootLattice m :=
    AddSubgroup.mem_addSubgroupOf.mp
      ((QuotientAddGroup.eq_zero_iff (N := subgroupInDual m) (2 • y)).mp (by
        rwa [QuotientAddGroup.mk_nsmul]))
  have hint (p : RootIdx m) : 2 * y.val p ∈ integers := by
    have h := (root_iff _).mp hR p
    rw [two_nsmul] at h
    change y.val p + y.val p ∈ integers at h
    simpa only [two_mul] using h
  choose u hu using hint
  change ∀ p, (u p : ℚ) = 2 * y.val p at hu
  let e : Fin s → ZMod 2 := fun j => (coord m u j 0 : ℤ)
  refine ⟨e, ?_⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply AddSubgroup.mem_addSubgroupOf.mpr
  apply (root_iff _).mpr
  intro p
  rcases p with ⟨j, i⟩
  have hpar := block_parity y.property hu j i.val i.isLt
  have hic : coord m u j i.val = u ⟨j, i⟩ := by simp [coord, i.isLt]
  rw [hic] at hpar
  have hval : ((e j).val : ℤ) = coord m u j 0 % 2 := ZMod.val_intCast _
  have hY : y.val ⟨j, i⟩ = (u ⟨j, i⟩ : ℚ) / 2 := by linarith only [hu ⟨j, i⟩]
  change liftBits m e ⟨j, i⟩ - y.val ⟨j, i⟩ ∈ integers
  rw [hY]
  by_cases he : i.val % 2 = 0
  · simp only [liftBits, he, if_true]
    have H := (half_sub_iff ((e j).val : ℤ) (u ⟨j, i⟩)).mpr (by rw [hval, hpar, if_pos he]; omega)
    simpa using H
  · simp only [liftBits, if_neg he]
    have H := (half_sub_iff 0 (u ⟨j, i⟩)).mpr (by rw [hpar, if_neg he]; rfl)
    simpa using H

lemma single_lift {s : ℕ} (m : Fin s → ℕ) (j : Fin s) :
    liftBits m (Pi.single j 1) = halfOdd m j := by
  funext p
  have hOne : ((1 : ZMod 2).val : ℚ) = 1 := by decide
  by_cases h₁ : p.1 = j <;> by_cases h₂ : p.2.val % 2 = 0 <;>
    simp [liftBits, halfOdd, h₁, h₂, hOne]

end OMA.X_arxiv_2610_39284

open OMA.S_arxiv_2610_39284 OMA.X_arxiv_2610_39284

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39284.main := by
  intro s m hm
  refine ⟨fromBits hm, fromBits_injective hm, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact fromBits_two hm a
    · exact torsion_comes_from_bits hm z
  · intro j
    have h : halfOdd m j ∈ dualLattice m := single_lift m j ▸ liftBits_dual hm (Pi.single j 1)
    refine ⟨h, ?_⟩
    exact congrArg (QuotientAddGroup.mk (s := subgroupInDual m)) (Subtype.ext (single_lift m j))
