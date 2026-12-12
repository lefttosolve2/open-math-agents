import OMAStatements.S_mo_44237

/-!
# Proof of MO 44237 (Universal non-degenerate map over the space of complete linear maps)

Self-contained proof (zero extra imports beyond `OMAStatements.S_mo_44237`) of
all four conjuncts of `OMA.S_mo_44237.main`:
- `part1`: Canonical graded bijection `Coimage M.f1 × KerSub M.f1 ≃ ImSub M.f1 × CokerQuot M.f1`.
- `part2`: Projective-scaling obstruction at genuine boundary points (`lam ≠ 0, 1`).
- `part3`: Global determinant obstruction in `Pic(M)` for non-trivial degeneration divisor `D ≠ 0`.
- `part4`: Concrete `n = 2` rank-1 witness over `F_3` (`lam = 2`) and `Pic(P^3) = Z` (`0 ≠ 2`).
-/

namespace OMA.S_mo_44237

/-! ## Helper Lemmas for Field and Vector-Space Algebra -/

private theorem vec_add_zero {K : FieldData} (V : VecSpace K) (v : V.carrier) :
    V.add v V.zero = v := by
  rw [V.add_comm, V.zero_add]

private theorem vec_add_right_neg {K : FieldData} (V : VecSpace K) (v : V.carrier) :
    V.add v (V.neg v) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem vec_add_left_cancel {K : FieldData} (V : VecSpace K) {u v w : V.carrier}
    (h : V.add u v = V.add u w) : v = w := by
  have h1 := congrArg (V.add (V.neg u)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

private theorem vec_smul_zero {K : FieldData} (V : VecSpace K) (a : K.carrier) :
    V.smul a V.zero = V.zero := by
  have h : V.add (V.smul a V.zero) (V.smul a V.zero) = V.add (V.smul a V.zero) V.zero := by
    rw [← V.smul_add, V.zero_add, vec_add_zero]
  exact vec_add_left_cancel V h

private theorem vec_zero_smul {K : FieldData} (V : VecSpace K) (v : V.carrier) :
    V.smul K.zero v = V.zero := by
  have h : V.add (V.smul K.zero v) (V.smul K.zero v) = V.add (V.smul K.zero v) V.zero := by
    rw [← V.add_smul, K.zero_add, vec_add_zero]
  exact vec_add_left_cancel V h

private theorem vec_neg_smul {K : FieldData} (V : VecSpace K) (a : K.carrier) (v : V.carrier) :
    V.smul (K.neg a) v = V.neg (V.smul a v) := by
  have h : V.add (V.smul a v) (V.smul (K.neg a) v) = V.add (V.smul a v) (V.neg (V.smul a v)) := by
    rw [← V.add_smul, K.add_comm, K.add_left_neg, vec_zero_smul, vec_add_right_neg]
  exact vec_add_left_cancel V h

private theorem field_sub_eq_zero {K : FieldData} {a b : K.carrier}
    (h : K.add a (K.neg b) = K.zero) : a = b := by
  have h1 := congrArg (fun x => K.add x b) h
  rw [K.add_assoc, K.add_left_neg, K.add_comm a K.zero, K.zero_add, K.zero_add] at h1
  exact h1

private theorem vec_smul_eq_imp_eq {K : FieldData} (V : VecSpace K) {a b : K.carrier} {v : V.carrier}
    (hv : v ≠ V.zero) (hEq : V.smul a v = V.smul b v) : a = b := by
  by_cases hab : K.add a (K.neg b) = K.zero
  · exact field_sub_eq_zero hab
  · exfalso
    let d := K.add a (K.neg b)
    have hdv : V.smul d v = V.zero := by
      show V.smul (K.add a (K.neg b)) v = V.zero
      rw [V.add_smul, hEq, vec_neg_smul, vec_add_right_neg]
    have hInv : K.mul (K.inv d) d = K.one := by
      rw [K.mul_comm]
      exact K.mul_inv_cancel d hab
    have hv0 : v = V.zero := by
      rw [← V.one_smul v, ← hInv, V.mul_smul, hdv, vec_smul_zero]
    exact hv hv0

/-! ## Part 1: Pointwise Graded Isomorphism -/

private theorem part1 {K : FieldData} {E F : VecSpace K} (M : CompleteMap2 E F) :
    ∃ (fwd : Coimage M.f1 × KerSub M.f1 → ImSub M.f1 × CokerQuot M.f1)
      (bwd : ImSub M.f1 × CokerQuot M.f1 → Coimage M.f1 × KerSub M.f1),
      (∀ p, bwd (fwd p) = p) ∧
      (∀ q, fwd (bwd q) = q) ∧
      (∀ x k, (fwd (Quot.mk (KerRel M.f1) x, k)).1.1 = M.f1.fn x) ∧
      (∀ c k, (fwd (c, k)).2 = M.f2 k) := by
  let coimToIm : Coimage M.f1 → ImSub M.f1 :=
    Quot.lift (fun x => ⟨M.f1.fn x, ⟨x, rfl⟩⟩) (fun _ _ h => Subtype.ext h)
  let imToCoim : ImSub M.f1 → Coimage M.f1 :=
    fun y => Quot.mk (KerRel M.f1) (Classical.choose y.2)
  let fwd : Coimage M.f1 × KerSub M.f1 → ImSub M.f1 × CokerQuot M.f1 :=
    fun p => (coimToIm p.1, M.f2 p.2)
  let bwd : ImSub M.f1 × CokerQuot M.f1 → Coimage M.f1 × KerSub M.f1 :=
    fun q => (imToCoim q.1, M.f2_inv q.2)
  refine ⟨fwd, bwd, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨c, k⟩
    apply Prod.ext
    · induction c using Quot.ind with
      | _ x =>
        have hImCoim : ∀ (y : ImSub M.f1), y.1 = M.f1.fn x → imToCoim y = Quot.mk (KerRel M.f1) x := by
          intro y hy
          apply Quot.sound
          exact (Classical.choose_spec y.2).trans hy
        exact hImCoim (coimToIm (Quot.mk (KerRel M.f1) x)) rfl
    · exact M.f2_left_inv k
  · rintro ⟨y, w⟩
    apply Prod.ext
    · exact Subtype.ext (Classical.choose_spec y.2)
    · exact M.f2_right_inv w

/-! ## Part 2: Projective-Scaling Obstruction -/

private theorem part2 {K : FieldData} {E F : VecSpace K} (M : CompleteMap2 E F) (lam : K.carrier)
    (_hLam0 : lam ≠ K.zero) (hLam1 : lam ≠ K.one)
    (hIm : ∃ x1 : E.carrier, M.f1.fn x1 ≠ F.zero)
    (hKer : ∃ k2 : KerSub M.f1, k2.1 ≠ E.zero)
    (fwd : Coimage M.f1 × KerSub M.f1 → ImSub M.f1 × CokerQuot M.f1)
    (hFwd1 : ∀ x k, (fwd (Quot.mk (KerRel M.f1) x, k)).1.1 = M.f1.fn x)
    (hFwd2 : ∀ c k, (fwd (c, k)).2 = M.f2 k) :
    ¬ ∃ mu : K.carrier,
      ∀ (p : Coimage M.f1 × KerSub M.f1),
        ((fwd p).1, smulCoker M.f1 lam (fwd p).2) =
        (smulIm M.f1 mu (fwd p).1, smulCoker M.f1 mu (fwd p).2) := by
  rintro ⟨mu, hMu⟩
  rcases hIm with ⟨x1, hx1⟩
  rcases hKer with ⟨k2, hk2⟩
  -- Step 1: evaluate on (q(x1), 0) to force mu = 1
  have h1 := congrArg (fun q => q.1.1) (hMu (Quot.mk (KerRel M.f1) x1, ⟨E.zero, M.f1.map_zero⟩))
  dsimp only [smulIm] at h1
  rw [hFwd1 x1 ⟨E.zero, M.f1.map_zero⟩] at h1
  have hMuEq1 : mu = K.one :=
    vec_smul_eq_imp_eq F hx1 (h1.symm.trans (F.one_smul (M.f1.fn x1)).symm)
  -- Step 2: evaluate on (q(0), k2) to force lam = mu
  have h2 := congrArg Prod.snd (hMu (Quot.mk (KerRel M.f1) E.zero, k2))
  rw [hFwd2 (Quot.mk (KerRel M.f1) E.zero) k2] at h2
  have hSmulLam := M.f2_smul lam k2
  have hSmulMu := M.f2_smul mu k2
  have hF2Eq : M.f2 ⟨E.smul lam k2.1, by rw [M.f1.map_smul, k2.2, vec_smul_zero]⟩ =
      M.f2 ⟨E.smul mu k2.1, by rw [M.f1.map_smul, k2.2, vec_smul_zero]⟩ := by
    rw [hSmulLam, hSmulMu]
    exact h2
  let kl : KerSub M.f1 := ⟨E.smul lam k2.1, by rw [M.f1.map_smul, k2.2, vec_smul_zero]⟩
  let km : KerSub M.f1 := ⟨E.smul mu k2.1, by rw [M.f1.map_smul, k2.2, vec_smul_zero]⟩
  have hKerEq : kl = km := (M.f2_left_inv kl).symm.trans ((congrArg M.f2_inv hF2Eq).trans (M.f2_left_inv km))
  have hValEq : E.smul lam k2.1 = E.smul mu k2.1 := congrArg Subtype.val hKerEq
  have hLamEqMu : lam = mu := vec_smul_eq_imp_eq E hk2 hValEq
  exact hLam1 (hLamEqMu.trans hMuEq1)

/-! ## Part 3: Global Determinant / Picard Obstruction -/

private theorem part3 (B : BundleDetModel) (E F : B.Bundle) (D : B.Pic.carrier)
    (hDet : B.det F = B.Pic.add (B.det E) D) (hD : D ≠ B.Pic.zero) :
    ¬ B.Iso E F := by
  intro hIso
  have hEq : B.det E = B.det F := B.det_of_iso E F hIso
  have hSum : B.Pic.add (B.det E) D = B.Pic.add (B.det E) B.Pic.zero := by
    rw [← hDet, ← hEq, B.Pic.add_comm (B.det E) B.Pic.zero, B.Pic.zero_add]
  have hCancel := congrArg (B.Pic.add (B.Pic.neg (B.det E))) hSum
  rw [← B.Pic.add_assoc, ← B.Pic.add_assoc, B.Pic.add_left_neg, B.Pic.zero_add, B.Pic.zero_add] at hCancel
  exact hD hCancel

/-! ## Part 4: Concrete `n = 2` Witness over `F_3` and `Pic(P^3) = Z` -/

private def f3Zero : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
private def f3One : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
private def f3Two : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

private def f3Add (a b : Fin 3) : Fin 3 :=
  ⟨(a.val + b.val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩

private def f3Neg (a : Fin 3) : Fin 3 :=
  ⟨(3 - a.val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩

private def f3Mul (a b : Fin 3) : Fin 3 :=
  ⟨(a.val * b.val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩

private def f3Inv (a : Fin 3) : Fin 3 := a

private def f3Field : FieldData where
  carrier := Fin 3
  zero := f3Zero
  one := f3One
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv := f3Inv
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

private theorem f3_right_distrib : ∀ a b c : Fin 3, f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by
  decide

private def f3Vec2 : VecSpace f3Field where
  carrier := Fin 3 × Fin 3
  zero := (f3Zero, f3Zero)
  add u v := (f3Add u.1 v.1, f3Add u.2 v.2)
  neg u := (f3Neg u.1, f3Neg u.2)
  smul a u := (f3Mul a u.1, f3Mul a u.2)
  add_assoc u v w := Prod.ext (f3Field.add_assoc u.1 v.1 w.1) (f3Field.add_assoc u.2 v.2 w.2)
  add_comm u v := Prod.ext (f3Field.add_comm u.1 v.1) (f3Field.add_comm u.2 v.2)
  zero_add v := Prod.ext (f3Field.zero_add v.1) (f3Field.zero_add v.2)
  add_left_neg v := Prod.ext (f3Field.add_left_neg v.1) (f3Field.add_left_neg v.2)
  smul_add a u v := Prod.ext (f3Field.left_distrib a u.1 v.1) (f3Field.left_distrib a u.2 v.2)
  add_smul a b v := Prod.ext (f3_right_distrib a b v.1) (f3_right_distrib a b v.2)
  mul_smul a b v := Prod.ext (f3Field.mul_assoc a b v.1) (f3Field.mul_assoc a b v.2)
  one_smul v := Prod.ext (f3Field.one_mul v.1) (f3Field.one_mul v.2)

private def rank1Map : LinMap f3Vec2 f3Vec2 where
  fn u := (u.1, f3Zero)
  map_zero := rfl
  map_add u v := by
    show (f3Add u.1 v.1, f3Zero) = (f3Add u.1 v.1, f3Add f3Zero f3Zero)
    rfl
  map_smul a u := by
    have h0 : f3Mul a f3Zero = f3Zero := by
      rcases a with ⟨n, hn⟩
      match n, hn with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    show (f3Mul a u.1, f3Zero) = (f3Mul a u.1, f3Mul a f3Zero)
    rw [h0]

private theorem f3_sub_zero_imp_eq : ∀ a b : Fin 3, f3Add a (f3Neg b) = f3Zero → a = b := by
  decide

private theorem f3_add_neg_self : ∀ a : Fin 3, f3Add a (f3Neg a) = f3Zero := by
  decide

private def completeMapF3 : CompleteMap2 f3Vec2 f3Vec2 where
  f1 := rank1Map
  f2 k := Quot.mk (CokerRel rank1Map) (f3Zero, k.1.2)
  f2_inv := Quot.lift (fun y => ⟨(f3Zero, y.2), rfl⟩) (by
    intro y1 y2 ⟨x, hx⟩
    apply Subtype.ext
    have hSnd : f3Add y1.2 (f3Neg y2.2) = f3Zero := congrArg Prod.snd hx
    exact Prod.ext rfl (f3_sub_zero_imp_eq y1.2 y2.2 hSnd))
  f2_left_inv k := by
    apply Subtype.ext
    rcases k with ⟨⟨x, y⟩, hk⟩
    have hx0 : x = f3Zero := congrArg Prod.fst hk
    exact Prod.ext hx0.symm rfl
  f2_right_inv := by
    refine Quot.ind (fun y => ?_)
    apply Quot.sound
    refine ⟨(f3Neg y.1, f3Zero), ?_⟩
    apply Prod.ext
    · change f3Add f3Zero (f3Neg y.1) = f3Neg y.1
      exact f3Field.zero_add (f3Neg y.1)
    · exact f3_add_neg_self y.2
  f2_zero := rfl
  f2_smul a k := by
    have h0 : f3Mul a f3Zero = f3Zero := by
      rcases a with ⟨n, hn⟩
      match n, hn with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    show Quot.mk (CokerRel rank1Map) (f3Zero, f3Mul a k.1.2) =
      Quot.mk (CokerRel rank1Map) (f3Mul a f3Zero, f3Mul a k.1.2)
    rw [h0]

private def picZ : PicGroup where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg

private def proj3DetModel : BundleDetModel where
  Pic := picZ
  Bundle := Int
  Iso a b := a = b
  det a := a
  det_of_iso _ _ h := h

private theorem part4 :
    ∃ (K : FieldData) (E F : VecSpace K) (M : CompleteMap2 E F) (lam : K.carrier)
      (B : BundleDetModel) (Eb Fb : B.Bundle) (D : B.Pic.carrier),
      lam ≠ K.zero ∧ lam ≠ K.one ∧
      (∃ x1 : E.carrier, M.f1.fn x1 ≠ F.zero) ∧
      (∃ k2 : KerSub M.f1, k2.1 ≠ E.zero) ∧
      B.det Fb = B.Pic.add (B.det Eb) D ∧
      D ≠ B.Pic.zero ∧
      ¬ B.Iso Eb Fb := by
  refine ⟨f3Field, f3Vec2, f3Vec2, completeMapF3, f3Two, proj3DetModel, (0 : Int), (2 : Int), (2 : Int),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases (congrArg Fin.val h)
  · intro h; cases (congrArg Fin.val h)
  · refine ⟨(f3One, f3Zero), ?_⟩
    intro h; cases (congrArg (fun p => p.1.val) h)
  · refine ⟨⟨(f3Zero, f3One), rfl⟩, ?_⟩
    intro h; cases (congrArg (fun p => p.2.val) h)
  · rfl
  · intro h; cases h
  · exact part3 proj3DetModel (0 : Int) (2 : Int) (2 : Int) rfl (by intro h; cases h)

end OMA.S_mo_44237

theorem OMA.solution : type_of% @OMA.S_mo_44237.main :=
  ⟨fun M => OMA.S_mo_44237.part1 M,
   fun M lam h0 h1 hI hK fwd hf1 hf2 => OMA.S_mo_44237.part2 M lam h0 h1 hI hK fwd hf1 hf2,
   fun B E F D hDet hD => OMA.S_mo_44237.part3 B E F D hDet hD,
   OMA.S_mo_44237.part4⟩
