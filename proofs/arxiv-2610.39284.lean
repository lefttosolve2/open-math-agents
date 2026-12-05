import OMAStatements.S_arxiv_2610_39284
import Mathlib

namespace OMA.P_arxiv_2610_39284

open OMA.S_arxiv_2610_39284

variable {s : ℕ} (m : Fin s → ℕ)

/-- The entries of `y` along block `j`, extended by zero. -/
noncomputable def Yj (y : RootIdx m → ℚ) (j : Fin s) (k : ℕ) : ℚ :=
  if h : k < 2 * m j - 1 then y ⟨j, ⟨k, h⟩⟩ else 0

lemma Yj_of_lt (y : RootIdx m → ℚ) (j : Fin s) (i : Fin (2 * m j - 1)) :
    Yj m y j i.val = y ⟨j, i⟩ := by
  simp [Yj, i.isLt]

lemma gram_eq (j : Fin s) (i i' : Fin (2 * m j - 1)) :
    gram m ⟨j, i'⟩ ⟨j, i⟩ =
      (-2) * (if i'.val = i.val then 1 else 0) +
        (if i'.val + 1 = i.val then 1 else 0) + (if i'.val = i.val + 1 then 1 else 0) := by
  unfold gram
  by_cases h : i'.val = i.val
  · have : i' = i := Fin.ext h
    subst this
    simp
  · have hne : (⟨j, i'⟩ : RootIdx m) ≠ ⟨j, i⟩ := by
      intro e
      apply h
      have := Sigma.mk.inj_iff.1 e
      rw [heq_iff_eq] at this
      rw [this.2]
    rw [if_neg hne, if_neg h]
    by_cases h1 : i'.val + 1 = i.val
    · rw [if_pos ⟨rfl, Or.inl h1⟩, if_pos h1, if_neg (by omega)]; ring
    · by_cases h2 : i'.val = i.val + 1
      · rw [if_pos ⟨rfl, Or.inr h2.symm⟩, if_neg h1, if_pos h2]; ring
      · rw [if_neg (by rintro ⟨_, h3 | h3⟩; exacts [h1 h3, h2 h3.symm]), if_neg h1, if_neg h2]; ring

lemma gram_ne (j j' : Fin s) (hj : j' ≠ j) (i : Fin (2 * m j - 1)) (i' : Fin (2 * m j' - 1)) :
    gram m ⟨j', i'⟩ ⟨j, i⟩ = 0 := by
  unfold gram
  have hne : (⟨j', i'⟩ : RootIdx m) ≠ ⟨j, i⟩ := fun e => hj (Sigma.mk.inj_iff.1 e).1
  rw [if_neg hne, if_neg (fun h => hj h.1)]

lemma sum_Yj (y : RootIdx m → ℚ) (j : Fin s) (c : ℕ) :
    ∑ k ∈ Finset.range (2 * m j - 1), Yj m y j k * (if k = c then 1 else 0) = Yj m y j c := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range] at h
    simp [Yj, h]

lemma form_single (y : RootIdx m → ℚ) (j : Fin s) (i : Fin (2 * m j - 1)) :
    form m y (Pi.single ⟨j, i⟩ 1) =
      -2 * Yj m y j i.val + Yj m y j (i.val + 1) +
        (if 0 < i.val then Yj m y j (i.val - 1) else 0) := by
  have h0 : form m y (Pi.single ⟨j, i⟩ 1) = ∑ q, y q * gram m q ⟨j, i⟩ := by
    simp [form, Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [h0, Fintype.sum_sigma, Finset.sum_eq_single j]
  · have h1 : ∀ i' : Fin (2 * m j - 1), y ⟨j, i'⟩ * gram m ⟨j, i'⟩ ⟨j, i⟩ =
        (fun k : ℕ => Yj m y j k * ((-2) * (if k = i.val then 1 else 0) +
          (if k + 1 = i.val then 1 else 0) + (if k = i.val + 1 then 1 else 0))) i'.val := by
      intro i'
      rw [gram_eq]
      simp only [Yj_of_lt]
    rw [Finset.sum_congr rfl (fun i' _ => h1 i'), Fin.sum_univ_eq_sum_range
      (fun k : ℕ => Yj m y j k * ((-2) * (if k = i.val then 1 else 0) +
          (if k + 1 = i.val then 1 else 0) + (if k = i.val + 1 then 1 else 0)))]
    simp only [mul_add, Finset.sum_add_distrib]
    have e2 : ∀ k : ℕ, Yj m y j k * ((-2) * (if k = i.val then (1 : ℚ) else 0)) =
        (-2) * (Yj m y j k * (if k = i.val then 1 else 0)) := fun k => by ring
    simp only [e2, ← Finset.mul_sum, sum_Yj]
    by_cases hi : 0 < i.val
    · have e3 : ∀ k : ℕ, (if k + 1 = i.val then (1 : ℚ) else 0) = (if k = i.val - 1 then 1 else 0) :=
        fun k => by congr 1; apply propext; omega
      simp only [e3, sum_Yj, if_pos hi]
      ring
    · have e3 : ∀ k : ℕ, (if k + 1 = i.val then (1 : ℚ) else 0) = 0 :=
        fun k => by rw [if_neg (by omega)]
      simp only [e3, mul_zero, Finset.sum_const_zero, if_neg hi]
      ring
  · intro j' _ hj
    exact Finset.sum_eq_zero fun i' _ => by rw [gram_ne m j j' hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma root_iff (v : RootIdx m → ℚ) : v ∈ rootLattice m ↔ ∀ p, ∃ z : ℤ, v p = z := by
  constructor
  · intro hv
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      intro p
      by_cases h : p = q
      · subst h; exact ⟨1, by simp [simpleRoot]⟩
      · exact ⟨0, by simp [simpleRoot, Pi.single_apply, h]⟩
    | zero => exact fun p => ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro p
      obtain ⟨a, ha⟩ := hx p
      obtain ⟨b, hb⟩ := hy p
      exact ⟨a + b, by simp [ha, hb]⟩
    | neg x _ hx =>
      intro p
      obtain ⟨a, ha⟩ := hx p
      exact ⟨-a, by simp [ha]⟩
  · intro hv
    choose z hz using hv
    have : v = ∑ p, z p • simpleRoot m p := by
      funext q
      simp [Finset.sum_apply, simpleRoot, Pi.single_apply, hz]
    rw [this]
    exact AddSubgroup.sum_mem _ fun p _ =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self p)) _

lemma dual_of (y : RootIdx m → ℚ) (hy : ∀ p, ∃ z : ℤ, form m y (Pi.single p 1) = z) :
    y ∈ dualLattice m := by
  intro r hr
  induction hr using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    exact hy q
  | zero => exact ⟨0, by simp⟩
  | add x y' _ _ hx hy' =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy'
    exact ⟨a + b, by rw [map_add, ha, hb]; push_cast; ring⟩
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨-a, by rw [map_neg, ha]; push_cast; ring⟩

lemma form_int_of_dual (y : RootIdx m → ℚ) (hy : y ∈ dualLattice m) (p : RootIdx m) :
    ∃ z : ℤ, form m y (Pi.single p 1) = z :=
  hy _ (AddSubgroup.subset_closure (Set.mem_range_self p))

lemma Yj_half (j j' : Fin s) (k : ℕ) :
    Yj m (halfOdd m j) j' k = if j' = j ∧ k % 2 = 0 ∧ k < 2 * m j' - 1 then 1 / 2 else 0 := by
  unfold Yj halfOdd
  by_cases hk : k < 2 * m j' - 1
  · rw [dif_pos hk]
    simp only [hk, and_true]
  · rw [dif_neg hk]
    simp [hk]

lemma half_mem (j : Fin s) : halfOdd m j ∈ dualLattice m := by
  apply dual_of
  rintro ⟨j', i⟩
  rw [form_single]
  simp only [Yj_half]
  by_cases hj : j' = j
  · subst hj
    have hL := i.isLt
    rcases Nat.even_or_odd i.val with he | ho
    · have h0 : i.val % 2 = 0 := Nat.even_iff.1 he
      refine ⟨-1, ?_⟩
      rw [if_pos ⟨rfl, h0, hL⟩, if_neg (by omega)]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · have h1 : i.val % 2 = 1 := Nat.odd_iff.1 ho
      have hm : 1 ≤ m j' := by omega
      refine ⟨1, ?_⟩
      rw [if_neg (by omega), if_pos ⟨rfl, by omega, by omega⟩, if_pos (by omega),
        if_pos ⟨rfl, by omega, by omega⟩]
      norm_num
  · exact ⟨0, by simp [hj]⟩

lemma parity (y : RootIdx m → ℚ) (hy : y ∈ dualLattice m) (h2 : ∀ p, ∃ z : ℤ, 2 * y p = z)
    (j : Fin s) : ∃ e : ZMod 2, ∀ i : Fin (2 * m j - 1), ∃ z : ℤ,
      y ⟨j, i⟩ - (if i.val % 2 = 0 then (e.val : ℚ) / 2 else 0) = z := by
  have hW : ∀ k : ℕ, ∃ z : ℤ, 2 * Yj m y j k = z := by
    intro k
    unfold Yj
    split_ifs
    · exact h2 _
    · exact ⟨0, by simp⟩
  choose W hW using hW
  have two0 : (2 : ZMod 2) = 0 := rfl
  have rel : ∀ k : ℕ, k + 1 < 2 * m j - 1 →
      (W (k + 1) : ZMod 2) + (if 0 < k then (W (k - 1) : ZMod 2) else 0) = 0 := by
    intro k hk
    obtain ⟨z, hz⟩ := form_int_of_dual m y hy ⟨j, ⟨k, by omega⟩⟩
    rw [form_single] at hz
    simp only at hz
    have hq : ((-2 * W k + W (k + 1) + (if 0 < k then W (k - 1) else 0) : ℤ) : ℚ) = ((2 * z : ℤ) : ℚ) := by
      have e := hW k
      have e1 := hW (k + 1)
      have e2 := hW (k - 1)
      push_cast
      split_ifs at hz ⊢ <;> linarith
    have hi := Int.cast_injective hq
    have := congrArg (Int.cast : ℤ → ZMod 2) hi
    push_cast at this
    split_ifs at this ⊢ <;> linear_combination this + ((W k : ZMod 2) + (z : ZMod 2)) * two0
  have claim : ∀ i : ℕ, i < 2 * m j - 1 →
      (W i : ZMod 2) = if i % 2 = 0 then (W 0 : ZMod 2) else 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | _ | i
      · simp
      · have := rel 0 hi
        simp only [lt_irrefl, if_false, add_zero, zero_add] at this
        simpa using this
      · have h := rel (i + 1) hi
        simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel] at h
        have ih' := ih i (by omega) (by omega)
        have e : (W (i + 2) : ZMod 2) = W i := by linear_combination h - (W i : ZMod 2) * two0
        rw [e, ih']
        have : (i + 2) % 2 = i % 2 := by omega
        rw [this]
  refine ⟨(W 0 : ZMod 2), fun i => ?_⟩
  have hyi : y ⟨j, i⟩ = (W i.val : ℚ) / 2 := by
    rw [← hW i.val, Yj_of_lt]; ring
  have hc := claim i.val i.isLt
  rw [hyi]
  split_ifs at hc ⊢ with hpar
  · have hv : ((W 0 : ZMod 2).val : ZMod 2) = (W 0 : ZMod 2) := ZMod.natCast_zmod_val _
    rw [← hv] at hc
    have hc' : ((W i.val : ℤ) : ZMod 2) = (((W 0 : ZMod 2).val : ℕ) : ℤ) := by
      rw [hc]; push_cast; rfl
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 hc'
    refine ⟨-t, ?_⟩
    have ht' : ((((W 0 : ZMod 2).val : ℕ) : ℤ) : ℚ) - (W i.val : ℚ) = 2 * t := by
      exact_mod_cast ht
    push_cast at ht' ⊢
    linarith
  · have hc' : ((W i.val : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := by rw [hc]; simp
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 hc'
    refine ⟨-t, ?_⟩
    have ht' : ((0 : ℤ) : ℚ) - (W i.val : ℚ) = 2 * t := by exact_mod_cast ht
    push_cast at ht' ⊢
    linarith

end OMA.P_arxiv_2610_39284

open OMA.S_arxiv_2610_39284 OMA.P_arxiv_2610_39284 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39284.main := by
  intro s m hm
  have two_half : ∀ j, (2 : ℤ) • halfOdd m j ∈ rootLattice m := by
    intro j
    rw [root_iff]
    intro p
    by_cases h : p.1 = j ∧ p.2.val % 2 = 0
    · exact ⟨1, by simp [halfOdd, h]⟩
    · exact ⟨0, by simp [halfOdd, h]⟩
  let gen : Fin s → Discr m := fun j =>
    QuotientAddGroup.mk (⟨halfOdd m j, half_mem m j⟩ : dualLattice m)
  have gen2 : ∀ j, (zmultiplesHom (Discr m) (gen j)) ((2 : ℕ) : ℤ) = 0 := by
    intro j
    rw [zmultiplesHom_apply, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    simpa using two_half j
  let φ : Fin s → (ZMod 2 →+ Discr m) := fun j =>
    ZMod.lift 2 ⟨zmultiplesHom (Discr m) (gen j), gen2 j⟩
  let f : (Fin s → ZMod 2) →+ Discr m :=
    ∑ j, (φ j).comp (Pi.evalAddMonoidHom (fun _ : Fin s => ZMod 2) j)
  have φapp : ∀ j (x : ZMod 2), φ j x = ((x.val : ℕ) : ℤ) • gen j := by
    intro j x
    have hx : x = (((x.val : ℕ) : ℤ) : ZMod 2) := by simp
    conv_lhs => rw [hx]
    rw [ZMod.lift_coe]
    rfl
  let rep : (Fin s → ZMod 2) → RootIdx m → ℚ := fun ε =>
    ∑ j, (((ε j).val : ℕ) : ℤ) • halfOdd m j
  have rep_mem : ∀ ε, rep ε ∈ dualLattice m := fun ε =>
    AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (half_mem m j) _
  have fapp : ∀ ε, f ε = QuotientAddGroup.mk (⟨rep ε, rep_mem ε⟩ : dualLattice m) := by
    intro ε
    have e1 : (⟨rep ε, rep_mem ε⟩ : dualLattice m) =
        ∑ j, (((ε j).val : ℕ) : ℤ) • (⟨halfOdd m j, half_mem m j⟩ : dualLattice m) := by
      apply Subtype.ext
      simp [rep]
    rw [e1, ← QuotientAddGroup.mk'_apply, map_sum]
    simp only [f, AddMonoidHom.finset_sum_apply, AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply, φapp, map_zsmul]
    rfl
  have rep_eval : ∀ ε j (i : Fin (2 * m j - 1)),
      rep ε ⟨j, i⟩ = if i.val % 2 = 0 then ((ε j).val : ℚ) / 2 else 0 := by
    intro ε j i
    simp only [rep, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hi : i.val % 2 = 0
      · simp [halfOdd, hi]
        ring
      · simp [halfOdd, hi]
    · intro b _ hb
      simp [halfOdd, Ne.symm hb]
    · simp
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro ε hε
    rw [fapp, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, root_iff] at hε
    funext j
    have hmj := hm j
    obtain ⟨z, hz⟩ := hε ⟨j, ⟨0, by omega⟩⟩
    have hz' : rep ε ⟨j, ⟨0, by omega⟩⟩ = z := hz
    rw [rep_eval] at hz'
    simp only [Nat.zero_mod, if_true] at hz'
    have hv := ZMod.val_lt (ε j)
    have h1 : ((ε j).val : ℚ) = 2 * z := by linarith
    have h2 : ((ε j).val : ℤ) = 2 * z := by exact_mod_cast h1
    have h0 : (ε j).val = 0 := by omega
    exact (ZMod.val_eq_zero _).1 h0
  · ext z
    constructor
    · rintro ⟨ε, rfl⟩
      show 2 • f ε = 0
      rw [← map_nsmul]
      have h2 : 2 • ε = 0 := by
        funext j
        simp only [Pi.smul_apply, Pi.zero_apply]
        generalize ε j = x
        fin_cases x <;> rfl
      rw [h2, map_zero]
    · intro hz
      change 2 • z = 0 at hz
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, root_iff] at hz
      have h2 : ∀ p, ∃ t : ℤ, 2 * (y : RootIdx m → ℚ) p = t := by
        intro p
        obtain ⟨t, ht⟩ := hz p
        refine ⟨t, ?_⟩
        rw [← ht]
        simp [two_mul]
      choose e he using fun j => parity m y y.2 h2 j
      refine ⟨e, ?_⟩
      rw [fapp, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, root_iff]
      rintro ⟨j, i⟩
      obtain ⟨t, ht⟩ := he j i
      refine ⟨t, ?_⟩
      have hr := rep_eval e j i
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply]
      show -(rep e ⟨j, i⟩) + (y : RootIdx m → ℚ) ⟨j, i⟩ = t
      rw [hr]
      linarith
  · intro j
    refine ⟨half_mem m j, ?_⟩
    simp only [f, AddMonoidHom.finset_sum_apply, AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, φapp, show (1 : ZMod 2).val = 1 from rfl]
      simp [gen]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero]
    · simp
