import OMAStatements.S_mo_321546
import Mathlib

/-!
Part 1 is elementary: the smooth locus is closed under the module operations (normality is
used for the action), and equivariant maps preserve fixed points. Part 2 uses cofinality and
basic facts about the iterated transition maps (identity, successor step, composition), which
are proved by eliminating the casts along equalities of natural numbers. Part 3 computes in
the explicit colimit of the system multiplication by p, and Part 4 instantiates it for Z and
Z/pZ.
-/

open OMA.S_mo_321546 in
theorem OMA.solution : type_of% @OMA.S_mo_321546.main := by
  have T0 : ∀ (D : SeqDirSys) (i : ℕ) (h : i ≤ i) (x : D.obj i),
      OMA.S_mo_321546.trans D i i h x = x := by
    intro D i h x
    unfold OMA.S_mo_321546.trans
    generalize Nat.add_sub_of_le h = e
    revert e
    generalize hd : i - i = d
    obtain rfl : d = 0 := by omega
    intro e
    rfl
  have T1 : ∀ (D : SeqDirSys) (i j : ℕ) (h : i ≤ j + 1) (h' : i ≤ j) (x : D.obj i),
      OMA.S_mo_321546.trans D i (j + 1) h x = D.step j (OMA.S_mo_321546.trans D i j h' x) := by
    intro D i j h h' x
    unfold OMA.S_mo_321546.trans
    generalize Nat.add_sub_of_le h = e1
    generalize Nat.add_sub_of_le h' = e2
    revert e1 e2
    generalize hd1 : j + 1 - i = d1
    generalize hd2 : j - i = d2
    obtain rfl : d1 = d2 + 1 := by omega
    intro e1 e2
    subst e2
    rfl
  have T2 : ∀ (D : SeqDirSys) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) (x : D.obj i),
      OMA.S_mo_321546.trans D j k hjk (OMA.S_mo_321546.trans D i j hij x) =
        OMA.S_mo_321546.trans D i k hik x := by
    intro D i j k hij hjk
    induction k, hjk using Nat.le_induction with
    | base =>
      intro hik x
      exact T0 D j _ (OMA.S_mo_321546.trans D i j hij x)
    | succ k hk ih =>
      intro hik x
      rw [T1 D j k _ hk, T1 D i k _ (le_trans hij hk), ih (le_trans hij hk)]
  have hmono : ∀ (φ : CofinalSeq) (j k : ℕ), j ≤ k → φ.fn j ≤ φ.fn k := by
    intro φ j k h
    induction k, h using Nat.le_induction with
    | base => exact le_refl _
    | succ k _ ih => exact le_trans ih (φ.mono k)
  have hsub : ∀ (D : SeqDirSys) (φ : CofinalSeq) (j k : ℕ) (h : j ≤ k) (h2 : φ.fn j ≤ φ.fn k)
      (x : D.obj (φ.fn j)),
      OMA.S_mo_321546.trans (subDirSys D φ) j k h x = OMA.S_mo_321546.trans D (φ.fn j) (φ.fn k) h2 x := by
    intro D φ j k h
    induction k, h using Nat.le_induction with
    | base =>
      intro h2 x
      exact (T0 (subDirSys D φ) j _ x).trans (T0 D (φ.fn j) h2 x).symm
    | succ k hk ih =>
      intro h2 x
      exact (T1 (subDirSys D φ) j k _ hk x).trans
        ((congrArg ((subDirSys D φ).step k) (ih (hmono φ j k hk) x)).trans
          (T2 D (φ.fn j) (φ.fn k) (φ.fn (k + 1)) (hmono φ j k hk) (φ.mono k) h2 x))
  have hEqv : ∀ D : SeqDirSys, Equivalence (ColimRel D) := by
    intro D
    refine ⟨fun a => ⟨a.1, le_refl _, le_refl _, rfl⟩, fun {a b} h => ?_, fun {a b c} h1 h2 => ?_⟩
    · obtain ⟨k, ha, hb, e⟩ := h
      exact ⟨k, hb, ha, e.symm⟩
    · obtain ⟨k1, ha, hb, e1⟩ := h1
      obtain ⟨k2, hb', hc, e2⟩ := h2
      refine ⟨max k1 k2, le_trans ha (le_max_left _ _), le_trans hc (le_max_right _ _), ?_⟩
      rw [← T2 D a.1 k1 (max k1 k2) ha (le_max_left _ _) (le_trans ha (le_max_left _ _)) a.2, e1,
        T2 D b.1 k1 (max k1 k2) hb (le_max_left _ _) (le_trans hb (le_max_left _ _)) b.2,
        ← T2 D b.1 k2 (max k1 k2) hb' (le_max_right _ _) (le_trans hb (le_max_left _ _)) b.2, e2,
        T2 D c.1 k2 (max k1 k2) hc (le_max_right _ _) (le_trans hc (le_max_right _ _)) c.2]
  have hexact : ∀ (D : SeqDirSys) (a b : Sigma D.obj),
      Quot.mk (ColimRel D) a = Quot.mk (ColimRel D) b → ColimRel D a b :=
    fun D a b h => (Equivalence.eqvGen_iff (hEqv D)).mp (Quot.eqvGen_exact h)
  have hit0 : ∀ (M : Type) (ab : AbGrp M) (p n : ℕ) (m : M),
      OMA.S_mo_321546.trans (mulPDirSys ab p) 0 n (Nat.zero_le n) m =
        iterFn (OMA.S_mo_321546.nsmul ab p) n m := by
    intro M ab p n m
    induction n with
    | zero => exact T0 (mulPDirSys ab p) 0 _ m
    | succ n ih =>
      exact (T1 (mulPDirSys ab p) 0 n _ (Nat.zero_le n) m).trans
        (congrArg (OMA.S_mo_321546.nsmul ab p) ih)
  have hcomm : ∀ (M : Type) (ab : AbGrp M) (p i j : ℕ) (h : i ≤ j) (x : M),
      OMA.S_mo_321546.trans (mulPDirSys ab p) i j h (OMA.S_mo_321546.nsmul ab p x) =
        OMA.S_mo_321546.nsmul ab p (OMA.S_mo_321546.trans (mulPDirSys ab p) i j h x) := by
    intro M ab p i j h
    induction j, h using Nat.le_induction with
    | base =>
      intro x
      exact (T0 (mulPDirSys ab p) i _ (OMA.S_mo_321546.nsmul ab p x)).trans
        (congrArg (OMA.S_mo_321546.nsmul ab p) (T0 (mulPDirSys ab p) i (le_refl i) x)).symm
    | succ j hj ih =>
      intro x
      exact (T1 (mulPDirSys ab p) i j _ hj (OMA.S_mo_321546.nsmul ab p x)).trans
        ((congrArg (OMA.S_mo_321546.nsmul ab p) (ih x)).trans
          (congrArg (OMA.S_mo_321546.nsmul ab p) (T1 (mulPDirSys ab p) i j (le_trans hj (Nat.le_succ j)) hj x)).symm)
  have hinj0 : ∀ (M : Type) (ab : AbGrp M) (p : ℕ),
      (∀ m₁ m₂ : M, OMA.S_mo_321546.nsmul ab p m₁ = OMA.S_mo_321546.nsmul ab p m₂ → m₁ = m₂) →
      ∀ m₁ m₂ : M, colimIn (mulPDirSys ab p) 0 m₁ = colimIn (mulPDirSys ab p) 0 m₂ → m₁ = m₂ := by
    intro M ab p htf m₁ m₂ h
    obtain ⟨k, _, _, e⟩ := hexact _ _ _ h
    have e' := (hit0 M ab p k m₁).symm.trans (e.trans (hit0 M ab p k m₂))
    have hi : ∀ (n : ℕ) (a b : M), iterFn (OMA.S_mo_321546.nsmul ab p) n a =
        iterFn (OMA.S_mo_321546.nsmul ab p) n b → a = b := by
      intro n
      induction n with
      | zero => intro a b h; exact h
      | succ n ih => intro a b h; exact ih a b (htf _ _ h)
    exact hi k _ _ e'
  have part3b : ∀ (M : Type) (ab : AbGrp M) (p : Nat),
      (∀ m : M, OMA.S_mo_321546.nsmul ab p m = ab.zero) → ∀ x y : Colim (mulPDirSys ab p), x = y := by
    intro M ab p hp
    have hz : ∀ z : Colim (mulPDirSys ab p), z = colimIn (mulPDirSys ab p) 0 ab.zero := by
      intro z
      obtain ⟨⟨i, m⟩, rfl⟩ := Quot.exists_rep z
      have key : OMA.S_mo_321546.trans (mulPDirSys ab p) i (i + 1) (Nat.le_succ i) m =
          OMA.S_mo_321546.trans (mulPDirSys ab p) 0 (i + 1) (Nat.zero_le _) ab.zero := by
        exact (T1 (mulPDirSys ab p) i i _ (le_refl i) m).trans ((hp _).trans
          ((hp _).symm.trans (T1 (mulPDirSys ab p) 0 i _ (Nat.zero_le i) ab.zero).symm))
      exact Quot.sound ⟨i + 1, Nat.le_succ i, Nat.zero_le _, key⟩
    intro x y
    exact (hz x).trans (hz y).symm
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, part3b, ?_⟩, ?_⟩
  · intro G M gG mM S
    have hinv : ∀ g, gG.inv (gG.inv g) = g := by
      intro g
      calc gG.inv (gG.inv g) = gG.mul (gG.inv (gG.inv g)) gG.one := (gG.mul_one _).symm
        _ = gG.mul (gG.inv (gG.inv g)) (gG.mul (gG.inv g) g) := by rw [gG.inv_mul]
        _ = gG.mul (gG.mul (gG.inv (gG.inv g)) (gG.inv g)) g := (gG.mul_assoc _ _ _).symm
        _ = g := by rw [gG.inv_mul, gG.one_mul]
    have hconj : ∀ g h, gG.mul g (gG.mul (gG.mul (gG.inv g) h) (gG.inv (gG.inv g))) =
        gG.mul h g := by
      intro g h
      rw [hinv g, ← gG.mul_assoc, ← gG.mul_assoc, gG.mul_inv, gG.one_mul]
    have hle : ∀ i j g, i ≤ j → S.mem j g → S.mem i g := by
      intro i j g hij
      induction j, hij using Nat.le_induction with
      | base => exact id
      | succ j _ ih => exact fun hm => ih (S.desc j hm)
    have hfix : ∀ i j m, i ≤ j → IsFixed mM S i m → IsFixed mM S j m :=
      fun i j m hij hf g hg => hf g (hle i j g hij hg)
    refine ⟨⟨⟨0, fun g _ => mM.act_zero g⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro x y ⟨i, hx⟩ ⟨j, hy⟩
      refine ⟨max i j, fun g hg => ?_⟩
      rw [mM.act_add, hfix i (max i j) x (le_max_left _ _) hx g hg,
        hfix j (max i j) y (le_max_right _ _) hy g hg]
    · rintro x ⟨i, hx⟩
      exact ⟨i, fun g hg => by rw [mM.act_neg, hx g hg]⟩
    · rintro g x ⟨i, hx⟩
      refine ⟨i, fun h hh => ?_⟩
      have hc := S.normal i (gG.inv g) hh
      calc mM.act h (mM.act g x) = mM.act (gG.mul h g) x := (mM.act_mul h g x).symm
        _ = mM.act (gG.mul g (gG.mul (gG.mul (gG.inv g) h) (gG.inv (gG.inv g)))) x := by
          rw [hconj]
        _ = mM.act g (mM.act (gG.mul (gG.mul (gG.inv g) h) (gG.inv (gG.inv g))) x) :=
          mM.act_mul _ _ _
        _ = mM.act g x := by rw [hx _ hc]
    · intro N mN φ hN n
      obtain ⟨i, hi⟩ := hN n
      exact ⟨i, fun g hg => by rw [← φ.map_act, hi g hg]⟩
    · intro A B C mA mB mC f g hinj hex
      have h1 : ∀ a, IsSmooth mA S a ↔ IsSmooth mB S (f.toFun a) := by
        intro a
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i, fun h hh => by rw [← f.map_act, hi h hh]⟩
        · rintro ⟨i, hi⟩
          exact ⟨i, fun h hh => hinj _ _ (by rw [f.map_act, hi h hh])⟩
      refine ⟨h1, ?_⟩
      intro b hb
      constructor
      · intro h0
        obtain ⟨a, rfl⟩ := (hex b).mp h0
        exact ⟨a, (h1 a).mpr hb, rfl⟩
      · rintro ⟨a, -, rfl⟩
        exact (hex _).mpr ⟨a, rfl⟩
  · intro G M gG mM S T hST m
    obtain ⟨hST, hTS⟩ := hST
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hST i
      exact ⟨j, fun h hh => hi h (hj h hh)⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hTS j
      exact ⟨i, fun h hh => hj h (hi h hh)⟩
  · intro D φ
    have hr1 : ∀ a b : Sigma (subDirSys D φ).obj, ColimRel (subDirSys D φ) a b →
        colimIn D (φ.fn a.1) a.2 = colimIn D (φ.fn b.1) b.2 := by
      rintro ⟨a, x⟩ ⟨b, y⟩ ⟨k, ha, hb, hxy⟩
      exact Quot.sound ⟨φ.fn k, hmono φ a k ha, hmono φ b k hb,
        (hsub D φ a k ha (hmono φ a k ha) x).symm.trans
          (hxy.trans (hsub D φ b k hb (hmono φ b k hb) y))⟩
    have hr2 : ∀ a b : Sigma D.obj, ColimRel D a b →
        colimIn (subDirSys D φ) (φ.cofinalIdx a.1)
          (OMA.S_mo_321546.trans D a.1 (φ.fn (φ.cofinalIdx a.1)) (φ.cofinal_le a.1) a.2) =
        colimIn (subDirSys D φ) (φ.cofinalIdx b.1)
          (OMA.S_mo_321546.trans D b.1 (φ.fn (φ.cofinalIdx b.1)) (φ.cofinal_le b.1) b.2) := by
      rintro ⟨a, x⟩ ⟨b, y⟩ ⟨k, ha, hb, hxy⟩
      have hxy' : OMA.S_mo_321546.trans D a k ha x = OMA.S_mo_321546.trans D b k hb y := hxy
      obtain ⟨J, hJa, hJb, hJk⟩ : ∃ J, φ.cofinalIdx a ≤ J ∧ φ.cofinalIdx b ≤ J ∧
          φ.cofinalIdx k ≤ J :=
        ⟨max (max (φ.cofinalIdx a) (φ.cofinalIdx b)) (φ.cofinalIdx k), by omega, by omega,
          by omega⟩
      have hkJ : k ≤ φ.fn J := le_trans (φ.cofinal_le k) (hmono φ _ _ hJk)
      have haJ : a ≤ φ.fn J := le_trans (φ.cofinal_le a) (hmono φ _ _ hJa)
      have hbJ : b ≤ φ.fn J := le_trans (φ.cofinal_le b) (hmono φ _ _ hJb)
      have key : OMA.S_mo_321546.trans (subDirSys D φ) (φ.cofinalIdx a) J hJa
            (OMA.S_mo_321546.trans D a (φ.fn (φ.cofinalIdx a)) (φ.cofinal_le a) x) =
          OMA.S_mo_321546.trans (subDirSys D φ) (φ.cofinalIdx b) J hJb
            (OMA.S_mo_321546.trans D b (φ.fn (φ.cofinalIdx b)) (φ.cofinal_le b) y) := by
        exact (hsub D φ _ J hJa (hmono φ _ _ hJa) _).trans
          ((T2 D a _ _ (φ.cofinal_le a) (hmono φ _ _ hJa) haJ x).trans
          ((T2 D a k (φ.fn J) ha hkJ haJ x).symm.trans
          ((congrArg (OMA.S_mo_321546.trans D k (φ.fn J) hkJ) hxy').trans
          ((T2 D b k (φ.fn J) hb hkJ hbJ y).trans
          ((T2 D b _ _ (φ.cofinal_le b) (hmono φ _ _ hJb) hbJ y).symm.trans
          (hsub D φ _ J hJb (hmono φ _ _ hJb) _).symm)))))
      exact Quot.sound ⟨J, hJa, hJb, key⟩
    refine ⟨Quot.lift (fun s : Sigma (subDirSys D φ).obj => colimIn D (φ.fn s.1) s.2) hr1,
      Quot.lift (fun s : Sigma D.obj => colimIn (subDirSys D φ) (φ.cofinalIdx s.1)
        (OMA.S_mo_321546.trans D s.1 (φ.fn (φ.cofinalIdx s.1)) (φ.cofinal_le s.1) s.2)) hr2,
      fun j x => rfl, ?_, ?_⟩
    · intro y
      obtain ⟨⟨a, x⟩, rfl⟩ := Quot.exists_rep y
      exact Quot.sound ⟨φ.fn (φ.cofinalIdx a), le_refl _, φ.cofinal_le a,
        T0 D (φ.fn (φ.cofinalIdx a)) (le_refl _) _⟩
    · intro z
      obtain ⟨⟨j, x⟩, rfl⟩ := Quot.exists_rep z
      obtain ⟨J, h1, h2⟩ : ∃ J, φ.cofinalIdx (φ.fn j) ≤ J ∧ j ≤ J :=
        ⟨max (φ.cofinalIdx (φ.fn j)) j, by omega, by omega⟩
      have key : OMA.S_mo_321546.trans (subDirSys D φ) (φ.cofinalIdx (φ.fn j)) J h1
            (OMA.S_mo_321546.trans D (φ.fn j) (φ.fn (φ.cofinalIdx (φ.fn j)))
              (φ.cofinal_le (φ.fn j)) x) =
          OMA.S_mo_321546.trans (subDirSys D φ) j J h2 x := by
        exact (hsub D φ _ J h1 (hmono φ _ _ h1) _).trans
          ((T2 D (φ.fn j) (φ.fn (φ.cofinalIdx (φ.fn j))) (φ.fn J) (φ.cofinal_le (φ.fn j))
            (hmono φ _ _ h1) (hmono φ _ _ h2) x).trans (hsub D φ j J h2 (hmono φ _ _ h2) x).symm)
      exact Quot.sound ⟨J, h1, h2, key⟩
  · intro M ab p f
    have f0 : f.toFun 0 = ab.zero := by
      have h := f.map_add 0 0
      rw [Int.add_zero] at h
      calc f.toFun 0 = ab.add (f.toFun 0) ab.zero := by rw [ab.add_comm, ab.zero_add]
        _ = ab.add (f.toFun 0) (ab.add (f.toFun 0) (ab.neg (f.toFun 0))) := by rw [ab.add_neg]
        _ = ab.add (ab.add (f.toFun 0) (f.toFun 0)) (ab.neg (f.toFun 0)) := by rw [ab.add_assoc]
        _ = ab.add (f.toFun 0) (ab.neg (f.toFun 0)) := by rw [← h]
        _ = ab.zero := ab.add_neg _
    have hf : ∀ n : ℕ, f.toFun (n : ℤ) = OMA.S_mo_321546.nsmul ab n (f.toFun 1) := by
      intro n
      induction n with
      | zero => exact f0
      | succ n ih =>
        show f.toFun ((n : ℤ) + 1) = ab.add (OMA.S_mo_321546.nsmul ab n (f.toFun 1)) (f.toFun 1)
        rw [f.map_add, ih]
    show f.toFun ((p : ℤ) * 1) = _
    rw [Int.mul_one]
    exact hf p
  · intro M ab p htf
    refine ⟨hinj0 M ab p htf, ?_⟩
    have hresp : ∀ a b : Sigma (mulPDirSys ab p).obj, ColimRel (mulPDirSys ab p) a b →
        colimIn (mulPDirSys ab p) a.1 (OMA.S_mo_321546.nsmul ab p a.2) =
          colimIn (mulPDirSys ab p) b.1 (OMA.S_mo_321546.nsmul ab p b.2) := by
      rintro ⟨a, x⟩ ⟨b, y⟩ ⟨k, ha, hb, e⟩
      exact Quot.sound ⟨k, ha, hb, (hcomm M ab p a k ha x).trans
        ((congrArg (OMA.S_mo_321546.nsmul ab p) e).trans (hcomm M ab p b k hb y).symm)⟩
    let mulP : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p) :=
      Quot.lift (fun s : Sigma (mulPDirSys ab p).obj =>
        colimIn (mulPDirSys ab p) s.1 (OMA.S_mo_321546.nsmul ab p s.2)) hresp
    have hitm : ∀ (n i : ℕ) (m : M), iterFn mulP n (colimIn (mulPDirSys ab p) i m) =
        colimIn (mulPDirSys ab p) i (iterFn (OMA.S_mo_321546.nsmul ab p) n m) := by
      intro n i m
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg mulP ih
    refine ⟨mulP, fun i m => rfl, ?_, ?_, ?_⟩
    · intro z₁ z₂ h
      obtain ⟨⟨i, m₁⟩, rfl⟩ := Quot.exists_rep z₁
      obtain ⟨⟨j, m₂⟩, rfl⟩ := Quot.exists_rep z₂
      obtain ⟨k, ha, hb, e⟩ := hexact _ _ _ h
      exact Quot.sound ⟨k, ha, hb, htf _ _ ((hcomm M ab p i k ha m₁).symm.trans
        (e.trans (hcomm M ab p j k hb m₂)))⟩
    · intro z
      obtain ⟨⟨i, m⟩, rfl⟩ := Quot.exists_rep z
      refine ⟨colimIn (mulPDirSys ab p) (i + 1) m, Quot.sound ⟨i + 1, le_refl _, Nat.le_succ i, ?_⟩⟩
      exact (T0 (mulPDirSys ab p) (i + 1) _ _).trans
        ((T1 (mulPDirSys ab p) i i _ (le_refl i) m).trans
          (congrArg ((mulPDirSys ab p).step i) (T0 (mulPDirSys ab p) i (le_refl i) m))).symm
    · intro z
      obtain ⟨⟨i, m⟩, rfl⟩ := Quot.exists_rep z
      exact ⟨i, m, (hitm i i m).trans (Quot.sound ⟨i, le_refl i, Nat.zero_le i,
        (T0 (mulPDirSys ab p) i _ _).trans (hit0 M ab p i m).symm⟩)⟩
  · intro p hp
    have hint : ∀ (n : ℕ) (a : ℤ), OMA.S_mo_321546.nsmul intAb n a = (n : ℤ) * a := by
      intro n a
      induction n with
      | zero =>
        show (0 : ℤ) = ((0 : ℕ) : ℤ) * a
        simp
      | succ n ih =>
        show OMA.S_mo_321546.nsmul intAb n a + a = ((n + 1 : ℕ) : ℤ) * a
        rw [ih]
        push_cast
        ring
    have htf : ∀ a b : ℤ, OMA.S_mo_321546.nsmul intAb p a = OMA.S_mo_321546.nsmul intAb p b →
        a = b := by
      intro a b h
      rw [hint, hint] at h
      exact mul_left_cancel₀ (by omega) h
    have hinj := hinj0 ℤ intAb p htf
    have hfin : ∀ (h0 : 0 < p) (n : ℕ) (m : Fin p),
        (OMA.S_mo_321546.nsmul (finModAb p h0) n m).val = n * m.val % p := by
      intro h0 n m
      induction n with
      | zero =>
        show 0 = 0 * m.val % p
        simp
      | succ n ih =>
        show ((OMA.S_mo_321546.nsmul (finModAb p h0) n m).val + m.val) % p = (n + 1) * m.val % p
        rw [ih, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
    refine ⟨hinj, fun h => absurd (hinj 1 0 h) (by omega), ?_⟩
    apply part3b
    intro m
    apply Fin.ext
    rw [hfin]
    exact Nat.mul_mod_right p m.val
