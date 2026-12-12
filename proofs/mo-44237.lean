import OMAStatements.S_mo_44237
import Mathlib
open OMA.S_mo_44237

theorem OMA.S_mo_44237.part1 {K : FieldData} {E F : VecSpace K} (M : CompleteMap2 E F) :
    ∃ (fwd : Coimage M.f1 × KerSub M.f1 → ImSub M.f1 × CokerQuot M.f1)
      (bwd : ImSub M.f1 × CokerQuot M.f1 → Coimage M.f1 × KerSub M.f1),
      (∀ p, bwd (fwd p) = p) ∧
      (∀ q, fwd (bwd q) = q) ∧
      (∀ x k, (fwd (Quot.mk (KerRel M.f1) x, k)).1.1 = M.f1.fn x) ∧
      (∀ c k, (fwd (c, k)).2 = M.f2 k) := by
  classical
  let lift : Coimage M.f1 → F.carrier := Quot.lift (fun x => M.f1.fn x) (fun _ _ h => h)
  have hlift : ∀ c : Coimage M.f1, ∃ x, M.f1.fn x = lift c := fun c =>
    Quot.ind (β := fun c => ∃ x, M.f1.fn x = lift c) (fun x => ⟨x, rfl⟩) c
  refine ⟨fun p => (⟨lift p.1, hlift p.1⟩, M.f2 p.2),
    fun q => (Quot.mk _ (Classical.choose q.1.2), M.f2_inv q.2), ?_, ?_, fun x k => rfl,
    fun c k => rfl⟩
  · rintro ⟨c, k⟩
    induction c using Quot.ind with
    | mk x =>
      refine Prod.ext ?_ (M.f2_left_inv k)
      apply Quot.sound
      exact Classical.choose_spec (hlift (Quot.mk _ x))
  · rintro ⟨y, q⟩
    refine Prod.ext (Subtype.ext ?_) (M.f2_right_inv q)
    exact Classical.choose_spec y.2

theorem OMA.S_mo_44237.part2 {K : FieldData} {E F : VecSpace K} (M : CompleteMap2 E F)
    (lam : K.carrier) (hl0 : lam ≠ K.zero) (hl1 : lam ≠ K.one)
    (hx : ∃ x1 : E.carrier, M.f1.fn x1 ≠ F.zero) (hk : ∃ k2 : KerSub M.f1, k2.1 ≠ E.zero)
    (fwd : Coimage M.f1 × KerSub M.f1 → ImSub M.f1 × CokerQuot M.f1)
    (h1 : ∀ x k, (fwd (Quot.mk (KerRel M.f1) x, k)).1.1 = M.f1.fn x)
    (h2 : ∀ c k, (fwd (c, k)).2 = M.f2 k) :
    ¬ ∃ mu : K.carrier, ∀ (p : Coimage M.f1 × KerSub M.f1),
      ((fwd p).1, smulCoker M.f1 lam (fwd p).2) =
      (smulIm M.f1 mu (fwd p).1, smulCoker M.f1 mu (fwd p).2) := by
  let GK : AddCommGroup K.carrier :=
    { add := K.add, zero := K.zero, neg := K.neg, add_assoc := K.add_assoc,
      zero_add := K.zero_add,
      add_zero := fun a => (K.add_comm a K.zero).trans (K.zero_add a),
      neg_add_cancel := K.add_left_neg,
      add_comm := K.add_comm,
      nsmul := fun n a => @Nat.rec (fun _ => K.carrier) K.zero (fun _ acc => K.add acc a) n,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      zsmul := fun z a => match z with
        | Int.ofNat n => @Nat.rec (fun _ => K.carrier) K.zero (fun _ acc => K.add acc a) n
        | Int.negSucc n => K.neg (@Nat.rec (fun _ => K.carrier) K.zero (fun _ acc => K.add acc a) (n + 1)),
      zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
  let GE : AddCommGroup E.carrier :=
    { add := E.add, zero := E.zero, neg := E.neg, add_assoc := E.add_assoc,
      zero_add := E.zero_add,
      add_zero := fun a => (E.add_comm a E.zero).trans (E.zero_add a),
      neg_add_cancel := E.add_left_neg,
      add_comm := E.add_comm,
      nsmul := fun n a => @Nat.rec (fun _ => E.carrier) E.zero (fun _ acc => E.add acc a) n,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      zsmul := fun z a => match z with
        | Int.ofNat n => @Nat.rec (fun _ => E.carrier) E.zero (fun _ acc => E.add acc a) n
        | Int.negSucc n => E.neg (@Nat.rec (fun _ => E.carrier) E.zero (fun _ acc => E.add acc a) (n + 1)),
      zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
  let GF : AddCommGroup F.carrier :=
    { add := F.add, zero := F.zero, neg := F.neg, add_assoc := F.add_assoc,
      zero_add := F.zero_add,
      add_zero := fun a => (F.add_comm a F.zero).trans (F.zero_add a),
      neg_add_cancel := F.add_left_neg,
      add_comm := F.add_comm,
      nsmul := fun n a => @Nat.rec (fun _ => F.carrier) F.zero (fun _ acc => F.add acc a) n,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      zsmul := fun z a => match z with
        | Int.ofNat n => @Nat.rec (fun _ => F.carrier) F.zero (fun _ acc => F.add acc a) n
        | Int.negSucc n => F.neg (@Nat.rec (fun _ => F.carrier) F.zero (fun _ acc => F.add acc a) (n + 1)),
      zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
  -- smul facts in F
  have zs : ∀ v : F.carrier, F.smul K.zero v = 0 := by
    intro v
    have h := F.add_smul K.zero K.zero v
    rw [K.zero_add] at h
    have h' : F.smul K.zero v + F.smul K.zero v = F.smul K.zero v + 0 := by
      rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  have szF : ∀ a : K.carrier, F.smul a (0 : F.carrier) = 0 := by
    intro a
    have h := F.smul_add a F.zero F.zero
    rw [F.zero_add] at h
    have h' : F.smul a 0 + F.smul a 0 = F.smul a 0 + 0 := by
      rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  have ns : ∀ (a : K.carrier) (v : F.carrier), F.smul (K.neg a) v = -(F.smul a v) := by
    intro a v
    have h := F.add_smul (K.neg a) a v
    rw [K.add_left_neg, zs] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have invs : ∀ (c : K.carrier), c ≠ K.zero → ∀ v : F.carrier, F.smul (K.inv c) (F.smul c v) = v := by
    intro c hc v
    rw [← F.mul_smul, K.mul_comm, K.mul_inv_cancel c hc, F.one_smul]
  -- f1 facts
  have fzero : M.f1.fn (0 : E.carrier) = 0 := M.f1.map_zero
  have fneg : ∀ z : E.carrier, M.f1.fn (-z) = -(M.f1.fn z) := by
    intro z
    have h := M.f1.map_add (E.neg z) z
    rw [E.add_left_neg, M.f1.map_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have fadd : ∀ u v : E.carrier, M.f1.fn (u + v) = M.f1.fn u + M.f1.fn v := M.f1.map_add
  -- CokerRel is an equivalence
  have eqv : ∀ a b, Relation.EqvGen (CokerRel M.f1) a b → CokerRel M.f1 a b := by
    intro a b h
    induction h with
    | rel x y hxy => exact hxy
    | refl x => exact ⟨0, by rw [fzero]; exact add_neg_cancel x⟩
    | symm x y _ ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨-z, ?_⟩
      rw [fneg]
      have hz' : x + -y = M.f1.fn z := hz
      rw [← hz']
      show y + -x = -(x + -y)
      abel
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨u, hu⟩ := ih1
      obtain ⟨v, hv⟩ := ih2
      refine ⟨u + v, ?_⟩
      have hu' : x + -y = M.f1.fn u := hu
      have hv' : y + -z = M.f1.fn v := hv
      rw [fadd, ← hu', ← hv']
      show x + -z = x + -y + (y + -z)
      abel
  rintro ⟨mu, hmu⟩
  obtain ⟨x1, hx1⟩ := hx
  obtain ⟨k2, hk2⟩ := hk
  have hp := hmu ((Quot.mk (KerRel M.f1) x1 : Coimage M.f1), k2)
  have e1 := congrArg (fun q => q.1.1) hp
  have e2 : smulCoker M.f1 lam (M.f2 k2) = smulCoker M.f1 mu (M.f2 k2) := by
    have e2' : smulCoker M.f1 lam (fwd ((Quot.mk (KerRel M.f1) x1 : Coimage M.f1), k2)).2 =
        smulCoker M.f1 mu (fwd ((Quot.mk (KerRel M.f1) x1 : Coimage M.f1), k2)).2 :=
      congrArg Prod.snd hp
    exact (congrArg (smulCoker M.f1 lam) (h2 _ k2).symm).trans
      (e2'.trans (congrArg (smulCoker M.f1 mu) (h2 _ k2)))
  simp only [smulIm, h1] at e1
  -- step (a): mu = 1
  have hmu1 : mu = K.one := by
    by_contra hne
    set c := K.add K.one (K.neg mu) with hcdef
    have hc : c ≠ K.zero := by
      intro h
      apply hne
      have h' : K.one + -mu = 0 := h
      exact (add_neg_eq_zero.mp h').symm
    have hcv : F.smul c (M.f1.fn x1) = 0 := by
      rw [hcdef, F.add_smul, F.one_smul, ns, ← e1]
      exact add_neg_cancel _
    apply hx1
    rw [← invs c hc (M.f1.fn x1), hcv, szF]
    rfl
  -- step (b)
  rw [hmu1] at e2
  obtain ⟨y, hy⟩ := Quot.exists_rep (M.f2 k2)
  rw [← hy] at e2
  have e3 : Quot.mk (CokerRel M.f1) (F.smul lam y) = Quot.mk (CokerRel M.f1) (F.smul K.one y) := e2
  rw [F.one_smul] at e3
  obtain ⟨x, hxr⟩ := eqv _ _ (Quot.eqvGen_exact e3)
  set d := K.add lam (K.neg K.one) with hddef
  have hd : d ≠ K.zero := by
    intro h
    apply hl1
    have h' : lam + -K.one = 0 := h
    exact add_neg_eq_zero.mp h'
  have hdy : F.smul d y = M.f1.fn x := by
    rw [hddef, F.add_smul, ns, F.one_smul]
    exact hxr
  have hy0 : Quot.mk (CokerRel M.f1) y = Quot.mk (CokerRel M.f1) F.zero := by
    apply Quot.sound
    refine ⟨E.smul (K.inv d) x, ?_⟩
    rw [M.f1.map_smul, ← hdy, invs d hd y]
    show y + -0 = y
    rw [neg_zero, add_zero]
  have hf : M.f2 k2 = M.f2 ⟨E.zero, M.f1.map_zero⟩ := by
    rw [M.f2_zero, ← hy, hy0]
  have := (M.f2_left_inv k2).symm.trans ((congrArg M.f2_inv hf).trans (M.f2_left_inv _))
  exact hk2 (congrArg Subtype.val this)

theorem OMA.S_mo_44237.part3 (B : BundleDetModel) (E F : B.Bundle) (D : B.Pic.carrier)
    (h : B.det F = B.Pic.add (B.det E) D) (hD : D ≠ B.Pic.zero) : ¬ B.Iso E F := by
  intro hiso
  have h2 := B.det_of_iso E F hiso
  rw [h2] at h
  have h3 := congrArg (B.Pic.add (B.Pic.neg (B.det F))) h
  rw [← B.Pic.add_assoc, B.Pic.add_left_neg, B.Pic.zero_add] at h3
  exact hD h3.symm

/-- The graded map sends (x mod ker, k) to (f1 x, f2 k), with inverse via a chosen preimage and
f2⁻¹; a uniform scalar μ would force μ = 1 on the nonzero image (field inverses) and then λ·q = q
on the nonzero cokernel class f2(k2), so (λ−1)y ∈ im f1 and y ∈ im f1, contradicting injectivity of
f2; isomorphic bundles have equal determinants; an explicit ℚ² example witnesses part 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_44237.main := by
  refine ⟨fun M => OMA.S_mo_44237.part1 M, fun M lam h0 h1 hx hk fwd hf1 hf2 =>
    OMA.S_mo_44237.part2 M lam h0 h1 hx hk fwd hf1 hf2, OMA.S_mo_44237.part3, ?_⟩
  let K : FieldData :=
    { carrier := ℚ, zero := 0, one := 1, add := (· + ·), neg := (- ·), mul := (· * ·),
      inv := (·⁻¹), zero_ne_one := by norm_num, add_assoc := add_assoc, add_comm := add_comm,
      zero_add := zero_add, add_left_neg := neg_add_cancel, mul_assoc := mul_assoc,
      mul_comm := mul_comm, one_mul := one_mul, left_distrib := mul_add,
      mul_inv_cancel := fun a h => mul_inv_cancel₀ h }
  let V : VecSpace K :=
    { carrier := ℚ × ℚ, zero := 0, add := (· + ·), neg := (- ·),
      smul := fun a v => ((a : ℚ) * v.1, (a : ℚ) * v.2),
      add_assoc := add_assoc, add_comm := add_comm, zero_add := zero_add,
      add_left_neg := neg_add_cancel,
      smul_add := fun a u v => Prod.ext (mul_add _ _ _) (mul_add _ _ _),
      add_smul := fun a b v => Prod.ext (add_mul _ _ _) (add_mul _ _ _),
      mul_smul := fun a b v => Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _),
      one_smul := fun v => Prod.ext (one_mul _) (one_mul _) }
  let f1 : LinMap V V :=
    { fn := fun v => (v.1, 0), map_zero := rfl,
      map_add := fun u v => Prod.ext rfl (by show (0 : ℚ) = 0 + 0; norm_num),
      map_smul := fun a v => Prod.ext rfl (by show (0 : ℚ) = a * 0; norm_num) }
  let f2inv : CokerQuot f1 → KerSub f1 :=
    Quot.lift (fun y : ℚ × ℚ => (⟨((0 : ℚ), y.2), rfl⟩ : KerSub f1)) (by
      rintro y1 y2 ⟨x, hx⟩
      apply Subtype.ext
      have h2 := congrArg Prod.snd hx
      change y1.2 + -y2.2 = 0 at h2
      exact Prod.ext rfl (show y1.2 = y2.2 by linarith))
  let M : CompleteMap2 V V :=
    { f1 := f1, f2 := fun k => Quot.mk _ k.1, f2_inv := f2inv,
      f2_left_inv := by
        intro k
        apply Subtype.ext
        have hk := k.2
        change (k.1.1, (0 : ℚ)) = (0, 0) at hk
        exact Prod.ext (congrArg Prod.fst hk).symm rfl
      f2_right_inv := by
        intro q
        induction q using Quot.ind with
        | mk y =>
          apply Quot.sound
          refine ⟨(-y.1, 0), ?_⟩
          exact Prod.ext (show (0 : ℚ) + -y.1 = -y.1 by ring) (show y.2 + -y.2 = 0 by ring)
      f2_zero := rfl
      f2_smul := fun a x => rfl }
  let PG : PicGroup :=
    { carrier := ℤ, zero := 0, add := (· + ·), neg := (- ·), add_assoc := add_assoc,
      add_comm := add_comm, zero_add := zero_add, add_left_neg := neg_add_cancel }
  let B : BundleDetModel :=
    { Pic := PG, Bundle := ℤ, Iso := fun a b => a = b, det := fun z => z,
      det_of_iso := fun _ _ h => h }
  refine ⟨K, V, V, M, (2 : ℚ), B, (0 : ℤ), (1 : ℤ), (1 : ℤ), ?_, ?_, ⟨((1 : ℚ), (0 : ℚ)), ?_⟩,
    ⟨⟨((0 : ℚ), (1 : ℚ)), rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · show (2 : ℚ) ≠ 0; norm_num
  · show (2 : ℚ) ≠ 1; norm_num
  · show ((1 : ℚ), (0 : ℚ)) ≠ (0, 0); simp
  · show ((0 : ℚ), (1 : ℚ)) ≠ (0, 0); simp
  · show (1 : ℤ) = 0 + 1; norm_num
  · show (1 : ℤ) ≠ 0; norm_num
  · show ¬ ((0 : ℤ) = 1); norm_num
