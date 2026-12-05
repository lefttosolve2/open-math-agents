import OMAStatements.S_arxiv_2610_39284

namespace OMA.Proof_arxiv_2610_39284

open OMA.S_arxiv_2610_39284

variable {s : ℕ} {m : Fin s → ℕ}

lemma form_simpleRoot (y : RootIdx m → ℚ) (k : RootIdx m) :
    form m y (simpleRoot m k) = ∑ p, y p * gram m p k := by
  simp [form, simpleRoot, Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Pi.single_apply]

lemma mem_root_of_int (x : RootIdx m → ℚ) (hx : ∀ p, ∃ n : ℤ, x p = n) :
    x ∈ rootLattice m := by
  choose n hn using hx
  have : x = ∑ p, n p • simpleRoot m p := by
    ext q
    simp [simpleRoot, Finset.sum_apply, Pi.single_apply, hn]
  rw [this]
  exact AddSubgroup.sum_mem _ fun p _ =>
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self p)) _

lemma int_of_mem_root {x : RootIdx m → ℚ} (hx : x ∈ rootLattice m) (p : RootIdx m) :
    ∃ n : ℤ, x p = n := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    by_cases h : p = q
    · subst h; exact ⟨1, by simp [simpleRoot]⟩
    · exact ⟨0, by simp [simpleRoot, h]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by simp [ha, hb]⟩
  | neg x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨-a, by simp [ha]⟩

lemma mem_dual_of (y : RootIdx m → ℚ) (hy : ∀ k, ∃ n : ℤ, form m y (simpleRoot m k) = n) :
    y ∈ dualLattice m := by
  show ∀ r ∈ rootLattice m, ∃ n : ℤ, form m y r = n
  intro r hr
  induction hr using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨q, rfl⟩ := hx; exact hy q
  | zero => exact ⟨0, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, by rw [map_add, ha, hb]; push_cast; ring⟩
  | neg x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨-a, by rw [map_neg, ha]; push_cast; ring⟩

lemma discr_eq_zero (x : dualLattice m) :
    (QuotientAddGroup.mk x : Discr m) = 0 ↔ ∀ p, ∃ n : ℤ, (x : RootIdx m → ℚ) p = n := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact ⟨fun h => int_of_mem_root h, mem_root_of_int _⟩

/-- Coordinates of a vector along the `j`-th chain, extended by zero. -/
def ext (m : Fin s → ℕ) (y : RootIdx m → ℚ) (j : Fin s) (i : ℕ) : ℚ :=
  if h : i < 2 * m j - 1 then y ⟨j, ⟨i, h⟩⟩ else 0

lemma form_block (y : RootIdx m → ℚ) (j : Fin s) (k : Fin (2 * m j - 1)) :
    form m y (simpleRoot m ⟨j, k⟩) = -2 * ext m y j k + ext m y j (k + 1) +
      (if k.val = 0 then 0 else ext m y j (k - 1)) := by
  rw [form_simpleRoot, Fintype.sum_sigma, Finset.sum_eq_single j]
  · set F : ℕ → ℚ := fun t : ℕ => ext m y j t * ((if t = k.val then -2 else 0) +
          (if t = k.val + 1 then 1 else 0) +
          (if k.val = 0 then 0 else if t = k.val - 1 then 1 else 0)) with hF
    have h1 : ∀ i : Fin (2 * m j - 1), y ⟨j, i⟩ * gram m ⟨j, i⟩ ⟨j, k⟩ = F i.val := by
      intro i
      simp only [hF, ext, i.isLt, dif_pos, Fin.eta]
      congr 1
      simp only [gram, Sigma.mk.inj_iff, heq_eq_eq, Fin.ext_iff, true_and]
      split_ifs <;> first | omega | norm_num
    rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range F, hF]
    have hk := k.isLt
    have e1 : (if k.val + 1 < 2 * m j - 1 then ext m y j (k + 1) else 0) = ext m y j (k + 1) := by
      split_ifs with h
      · rfl
      · simp [ext, h]
    by_cases hk0 : k.val = 0
    · simp only [if_pos hk0, add_zero, mul_add, mul_ite, mul_zero, mul_one,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
      rw [if_pos hk, e1]; ring
    · have hk1 : k.val - 1 < 2 * m j - 1 := by omega
      simp only [if_neg hk0, mul_add, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_range]
      rw [if_pos hk, if_pos hk1, e1]; ring
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro i _
    simp [gram, hb]
  · simp

lemma parity (n : ℕ) (A : ℕ → ℤ) (h0 : 0 < n → 2 ∣ A 1)
    (hstep : ∀ t, t + 1 < n → 2 ∣ A t + A (t + 1 + 1)) :
    ∀ i, i < n → (i % 2 = 1 → 2 ∣ A i) ∧ (i % 2 = 0 → 2 ∣ A i - A 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, ih, hi with
    | 0, _, _ => simp
    | 1, _, hi => exact ⟨fun _ => h0 (by omega), by omega⟩
    | t + 1 + 1, ih, hi =>
      have h := ih t (by omega) (by omega)
      have hs := hstep t (by omega)
      constructor
      · intro h'; have := h.1 (by omega); omega
      · intro h'; have := h.2 (by omega); omega

lemma halfOdd_mem (j : Fin s) : halfOdd m j ∈ dualLattice m := by
  apply mem_dual_of
  rintro ⟨j', k⟩
  rw [form_block]
  have hk := k.isLt
  by_cases hj : j' = j
  · subst hj
    have E : ∀ t, ext m (halfOdd m j') j' t =
        if t < 2 * m j' - 1 ∧ t % 2 = 0 then 1 / 2 else 0 := by
      intro t
      by_cases h : t < 2 * m j' - 1 <;> simp [ext, halfOdd, h]
    rcases Nat.mod_two_eq_zero_or_one k.val with h | h
    · refine ⟨-1, ?_⟩
      simp only [E]
      split_ifs <;> first | omega | norm_num
    · refine ⟨1, ?_⟩
      simp only [E]
      split_ifs <;> first | omega | norm_num
  · refine ⟨0, ?_⟩
    have E : ∀ t, ext m (halfOdd m j) j' t = 0 := by
      intro t; unfold ext halfOdd; simp [hj]
    simp [E]

end OMA.Proof_arxiv_2610_39284

open OMA.S_arxiv_2610_39284 OMA.Proof_arxiv_2610_39284 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39284.main := by
  intro s m hm
  let w : (Fin s → ZMod 2) → RootIdx m → ℚ := fun c => ∑ j, (c j).val • halfOdd m j
  have hw : ∀ c (p : RootIdx m),
      w c p = if p.2.val % 2 = 0 then ((c p.1).val : ℚ) / 2 else 0 := by
    rintro c ⟨j, i⟩
    simp only [w, Finset.sum_apply, nsmul_eq_mul]
    by_cases h : i.val % 2 = 0 <;> simp [halfOdd, h, -ZMod.natCast_val, div_eq_mul_inv]
  have hwm : ∀ c, w c ∈ dualLattice m := fun c =>
    AddSubgroup.sum_mem _ fun j _ => AddSubgroup.nsmul_mem _ (halfOdd_mem j) _
  let e : Fin s → Discr m := fun j => QuotientAddGroup.mk ⟨halfOdd m j, halfOdd_mem j⟩
  have h2e : ∀ j, (2 : ℤ) • e j = 0 := by
    intro j
    rw [← QuotientAddGroup.mk_zsmul, discr_eq_zero]
    intro p
    refine ⟨if p.1 = j ∧ p.2.val % 2 = 0 then 1 else 0, ?_⟩
    simp only [AddSubgroup.coe_zsmul, Pi.smul_apply, halfOdd]
    split_ifs <;> norm_num
  let g : Fin s → (ZMod 2 →+ Discr m) := fun j =>
    ZMod.lift 2 ⟨zmultiplesHom (Discr m) (e j), by rw [zmultiplesHom_apply]; exact_mod_cast h2e j⟩
  have hg : ∀ j (t : ZMod 2), g j t = t.val • e j := by
    intro j t
    conv_lhs => rw [← ZMod.natCast_zmod_val t, ← Int.cast_natCast, ZMod.lift_coe]
    simp only [zmultiplesHom_apply, natCast_zsmul]
  let f : (Fin s → ZMod 2) →+ Discr m :=
    ∑ j, (g j).comp (Pi.evalAddMonoidHom (fun _ : Fin s => ZMod 2) j)
  have hf : ∀ c, f c = QuotientAddGroup.mk ⟨w c, hwm c⟩ := by
    intro c
    simp only [f, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply, hg]
    have hs : (⟨w c, hwm c⟩ : dualLattice m) =
        ∑ j, (c j).val • (⟨halfOdd m j, halfOdd_mem j⟩ : dualLattice m) := by
      apply Subtype.ext
      simp [w]
    rw [hs, ← QuotientAddGroup.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_nsmul]
    rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hf, discr_eq_zero] at hc
    funext j
    have h1 : 0 < 2 * m j - 1 := by have := hm j; omega
    obtain ⟨n, hn⟩ := hc ⟨j, ⟨0, h1⟩⟩
    change w c _ = _ at hn
    rw [hw] at hn
    simp only [Nat.zero_mod, ↓reduceIte] at hn
    have hv : (((c j).val : ℤ) : ℚ) = ((2 * n : ℤ) : ℚ) := by push_cast; linarith
    have hv' : ((c j).val : ℤ) = 2 * n := by exact_mod_cast hv
    have := ZMod.val_lt (c j)
    exact (ZMod.val_eq_zero _).1 (by omega)
  · ext z
    constructor
    · rintro ⟨c, rfl⟩
      show 2 • f c = 0
      rw [← map_nsmul]
      convert map_zero f
      funext j
      have : ∀ x : ZMod 2, 2 • x = 0 := by decide
      exact this _
    · intro hz
      induction z using QuotientAddGroup.induction_on with
      | H x =>
        have hz' : (2 • QuotientAddGroup.mk x : Discr m) = 0 := hz
        rw [← QuotientAddGroup.mk_nsmul, discr_eq_zero] at hz'
        choose a ha using hz'
        set y : RootIdx m → ℚ := (x : RootIdx m → ℚ) with hy_def
        have ha' : ∀ p, 2 * y p = a p := by
          intro p
          have := ha p
          simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul] at this
          push_cast at this
          exact this
        have hyk : ∀ k, ∃ N : ℤ, form m y (simpleRoot m k) = N := fun k =>
          x.2 _ (AddSubgroup.subset_closure (Set.mem_range_self k))
        have hpar : ∀ j, ∀ i : Fin (2 * m j - 1),
            (i.val % 2 = 1 → 2 ∣ a ⟨j, i⟩) ∧
              (i.val % 2 = 0 → 2 ∣ a ⟨j, i⟩ - a ⟨j, ⟨0, by have := i.isLt; omega⟩⟩) := by
          intro j i
          let A : ℕ → ℤ := fun t => if h : t < 2 * m j - 1 then a ⟨j, ⟨t, h⟩⟩ else 0
          have hA : ∀ t, (2 : ℚ) * ext m y j t = A t := by
            intro t
            by_cases h : t < 2 * m j - 1
            · simp [ext, A, h, ha']
            · simp [ext, A, h]
          have h0 : 0 < 2 * m j - 1 → 2 ∣ A 1 := by
            intro hn
            obtain ⟨N, hN⟩ := hyk ⟨j, ⟨0, hn⟩⟩
            rw [form_block] at hN
            simp only [↓reduceIte, add_zero, zero_add] at hN
            have h2 : (A 1 : ℚ) - 2 * A 0 = ((2 * N : ℤ) : ℚ) := by
              push_cast; linarith [hA 0, hA 1]
            have h3 : A 1 - 2 * A 0 = 2 * N := by exact_mod_cast h2
            omega
          have hstep : ∀ t, t + 1 < 2 * m j - 1 → 2 ∣ A t + A (t + 1 + 1) := by
            intro t ht
            obtain ⟨N, hN⟩ := hyk ⟨j, ⟨t + 1, ht⟩⟩
            rw [form_block] at hN
            simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte] at hN
            have h2 : (A t : ℚ) + A (t + 1 + 1) - 2 * A (t + 1) = ((2 * N : ℤ) : ℚ) := by
              push_cast; linarith [hA t, hA (t + 1), hA (t + 1 + 1)]
            have h3 : A t + A (t + 1 + 1) - 2 * A (t + 1) = 2 * N := by exact_mod_cast h2
            omega
          have key := parity _ A h0 hstep i.val i.isLt
          have hAi : A i.val = a ⟨j, i⟩ := by simp [A, i.isLt]
          have hA0 : A 0 = a ⟨j, ⟨0, by have := i.isLt; omega⟩⟩ := by
            simp [A, show 0 < 2 * m j - 1 by have := i.isLt; omega]
          rw [← hAi, ← hA0]
          exact key
        let c : Fin s → ZMod 2 := fun j => (a ⟨j, ⟨0, by have := hm j; omega⟩⟩ : ZMod 2)
        refine ⟨c, ?_⟩
        rw [hf, eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, discr_eq_zero]
        rintro ⟨j, i⟩
        simp only [AddSubgroup.coe_sub, Pi.sub_apply]
        rw [hw]
        have hyp := ha' ⟨j, i⟩
        obtain ⟨hodd, heven⟩ := hpar j i
        by_cases h : i.val % 2 = 0
        · rw [if_pos h]
          have hv : ((c j).val : ℤ) = a ⟨j, ⟨0, by have := hm j; omega⟩⟩ % 2 :=
            ZMod.val_intCast _
          have hd := heven h
          obtain ⟨q, hq⟩ : (2 : ℤ) ∣ a ⟨j, i⟩ - (c j).val := by omega
          refine ⟨q, ?_⟩
          have hq' : ((a ⟨j, i⟩ : ℤ) : ℚ) - (((c j).val : ℤ) : ℚ) = 2 * q := by
            exact_mod_cast hq
          push_cast at hq'
          linarith
        · rw [if_neg h]
          obtain ⟨q, hq⟩ := hodd (by omega)
          refine ⟨q, ?_⟩
          have hq' : ((a ⟨j, i⟩ : ℤ) : ℚ) = 2 * q := by exact_mod_cast hq
          linarith
  · intro j
    refine ⟨halfOdd_mem j, ?_⟩
    rw [hf]
    congr 2
    funext p
    rw [hw]
    by_cases hp : p.1 = j
    · subst hp
      by_cases h : p.2.val % 2 = 0 <;> simp [halfOdd, h, ZMod.val_one, -ZMod.natCast_val]
    · by_cases h : p.2.val % 2 = 0 <;> simp [halfOdd, h, hp]
