import OMAStatements.S_mo_321546

/-
Crux
  ∀ (D : SeqDirSys) (φ : CofinalSeq) (i j : Nat) (h : i ≤ j)
    (x : D.obj (φ.fn i)),
    trans (subDirSys D φ) i j h x =
      trans D (φ.fn i) (φ.fn j) (cofinal_mono φ h) x
Here cofinal_mono φ h is the inequality obtained by iterating φ.mono.
-/

open OMA.S_mo_321546

private theorem trans_eq_iter (D : SeqDirSys) {i j : Nat} (h : i ≤ j)
    (d : Nat) (e : i + d = j) (x : D.obj i) :
    trans D i j h x = e ▸ iterStep D i d x := by
  have transport (r : Nat) (er : i + r = j) (hr : r = d) :
      (er ▸ iterStep D i r x) = (e ▸ iterStep D i d x) := by
    subst r
    rfl
  exact transport (j - i) (Nat.add_sub_of_le h) (by omega)

private theorem trans_refl (D : SeqDirSys) (i : Nat) (x : D.obj i) :
    trans D i i (Nat.le_refl i) x = x := by
  exact trans_eq_iter D (Nat.le_refl i) 0 rfl x

private theorem step_cast (D : SeqDirSys) {a b : Nat} (e : a = b) (x : D.obj a) :
    (congrArg (· + 1) e ▸ D.step a x) = D.step b (e ▸ x) := by
  cases e
  rfl

private theorem trans_succ (D : SeqDirSys) {i j : Nat} (h : i ≤ j) (x : D.obj i) :
    trans D i (j + 1) (Nat.le_succ_of_le h) x = D.step j (trans D i j h x) := by
  have e := Nat.add_sub_of_le h
  have es : i + (j - i + 1) = j + 1 := congrArg (· + 1) e
  calc
    _ = (es ▸ iterStep D i (j - i + 1) x) :=
      trans_eq_iter D (Nat.le_succ_of_le h) (j - i + 1) es x
    _ = _ := step_cast D e (iterStep D i (j - i) x)

private theorem trans_comp (D : SeqDirSys) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k)
    (x : D.obj i) :
    trans D j k hjk (trans D i j hij x) = trans D i k (Nat.le_trans hij hjk) x := by
  induction hjk with
  | refl => rw [trans_refl]
  | step hjk ih => rw [trans_succ D hjk, trans_succ D (Nat.le_trans hij hjk), ih]

private theorem cofinal_mono (φ : CofinalSeq) {i j : Nat} (h : i ≤ j) : φ.fn i ≤ φ.fn j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (φ.mono _)

private theorem trans_sub (D : SeqDirSys) (φ : CofinalSeq) {i j : Nat} (h : i ≤ j)
    (x : D.obj (φ.fn i)) :
    trans (subDirSys D φ) i j h x = trans D (φ.fn i) (φ.fn j) (cofinal_mono φ h) x := by
  induction h with
  | refl =>
    exact (trans_refl (subDirSys D φ) i x).trans (trans_refl D (φ.fn i) x).symm
  | @step j hj ih =>
    exact (trans_succ (subDirSys D φ) hj x).trans
      ((congrArg ((subDirSys D φ).step j) ih).trans (trans_comp D (cofinal_mono φ hj) (φ.mono j) x))

private theorem trans_eq_later (D : SeqDirSys) {i j k l : Nat}
    (hi : i ≤ k) (hj : j ≤ k) (hk : k ≤ l) {x : D.obj i} {y : D.obj j}
    (h : trans D i k hi x = trans D j k hj y) :
    trans D i l (Nat.le_trans hi hk) x = trans D j l (Nat.le_trans hj hk) y :=
  (trans_comp D hi hk x).symm.trans
    ((congrArg (trans D k l hk) h).trans (trans_comp D hj hk y))

private def colimSetoid (D : SeqDirSys) : Setoid (Sigma D.obj) where
  r := ColimRel D
  iseqv := {
    refl := fun a => ⟨a.1, Nat.le_refl _, Nat.le_refl _, rfl⟩
    symm := by
      rintro a b ⟨k, ha, hb, h⟩
      exact ⟨k, hb, ha, h.symm⟩
    trans := by
      rintro a b c ⟨k, ha, hb, hab⟩ ⟨l, hb', hc, hbc⟩
      have hk : k ≤ max k l := Nat.le_max_left k l
      have hl : l ≤ max k l := Nat.le_max_right k l
      exact ⟨max k l, Nat.le_trans ha hk, Nat.le_trans hc hl,
        (trans_eq_later D ha hb hk hab).trans (trans_eq_later D hb' hc hl hbc)⟩ }

private theorem colim_eq_iff (D : SeqDirSys) (i j : Nat) (x : D.obj i) (y : D.obj j) :
    colimIn D i x = colimIn D j y ↔ ColimRel D ⟨i, x⟩ ⟨j, y⟩ :=
  ⟨fun h => @Quotient.exact _ (colimSetoid D) ⟨i, x⟩ ⟨j, y⟩ h, Quot.sound⟩

private theorem colim_push (D : SeqDirSys) {i j : Nat} (h : i ≤ j) (x : D.obj i) :
    colimIn D i x = colimIn D j (trans D i j h x) :=
  (colim_eq_iff D _ _ _ _).2 ⟨j, h, Nat.le_refl _, (trans_refl D j _).symm⟩

private theorem colim_cofinal (D : SeqDirSys) (φ : CofinalSeq) :
    ∃ (toColim : Colim (subDirSys D φ) → Colim D)
      (fromColim : Colim D → Colim (subDirSys D φ)),
      (∀ j x, toColim (colimIn (subDirSys D φ) j x) = colimIn D (φ.fn j) x) ∧
      (∀ y, toColim (fromColim y) = y) ∧
      (∀ x, fromColim (toColim x) = x) := by
  let toColim : Colim (subDirSys D φ) → Colim D :=
    Quot.lift (fun a => colimIn D (φ.fn a.1) a.2) (by
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, hi, hj, h⟩
      exact (colim_eq_iff D _ _ _ _).2 ⟨φ.fn k, cofinal_mono φ hi, cofinal_mono φ hj,
        (trans_sub D φ hi x).symm.trans (h.trans (trans_sub D φ hj y))⟩)
  have inj : Function.Injective toColim := by
    intro a b
    refine Quot.inductionOn a (fun a => Quot.inductionOn b (fun b => ?_))
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    intro h
    obtain ⟨k, hi, hj, hxy⟩ := (colim_eq_iff D (φ.fn i) (φ.fn j) x y).1 h
    let t := max (max i j) (φ.cofinalIdx k)
    have hit : i ≤ t := Nat.le_trans (Nat.le_max_left i j) (Nat.le_max_left _ _)
    have hjt : j ≤ t := Nat.le_trans (Nat.le_max_right i j) (Nat.le_max_left _ _)
    have hkt : k ≤ φ.fn t :=
      Nat.le_trans (φ.cofinal_le k) (cofinal_mono φ (Nat.le_max_right _ _))
    exact (colim_eq_iff (subDirSys D φ) i j x y).2 ⟨t, hit, hjt,
      (trans_sub D φ hit x).trans
        ((trans_eq_later D hi hj hkt hxy).trans (trans_sub D φ hjt y).symm)⟩
  have surj : Function.Surjective toColim := by
    intro b
    refine Quot.inductionOn b (fun ⟨i, x⟩ => ?_)
    let j := φ.cofinalIdx i
    have h := φ.cofinal_le i
    exact ⟨colimIn (subDirSys D φ) j (trans D i (φ.fn j) h x), (colim_push D h x).symm⟩
  let fromColim : Colim D → Colim (subDirSys D φ) := fun y => Classical.choose (surj y)
  have rightInv (y : Colim D) : toColim (fromColim y) = y := Classical.choose_spec (surj y)
  exact ⟨toColim, fromColim, (fun _ _ => rfl), rightInv, fun x => inj (rightInv (toColim x))⟩

private theorem mulP_trans_succ {M : Type} (ab : AbGrp M) (p : Nat) {i j : Nat} (h : i ≤ j)
    (x : M) :
    trans (mulPDirSys ab p) i (j + 1) (Nat.le_succ_of_le h) x =
      nsmul ab p (trans (mulPDirSys ab p) i j h x) :=
  trans_succ (mulPDirSys ab p) h x

private theorem mulP_trans_comm {M : Type} (ab : AbGrp M) (p : Nat) {i j : Nat} (h : i ≤ j)
    (x : M) :
    trans (mulPDirSys ab p) i j h (nsmul ab p x) =
      nsmul ab p (trans (mulPDirSys ab p) i j h x) := by
  induction h with
  | refl =>
    exact (trans_refl (mulPDirSys ab p) i (nsmul ab p x)).trans
      (congrArg (nsmul ab p) (trans_refl (mulPDirSys ab p) i x).symm)
  | step h ih =>
    exact (mulP_trans_succ ab p h (nsmul ab p x)).trans
      ((congrArg (nsmul ab p) ih).trans (congrArg (nsmul ab p) (mulP_trans_succ ab p h x).symm))

private theorem mulP_trans_inj {M : Type} (ab : AbGrp M) (p : Nat)
    (hp : Function.Injective (nsmul ab p)) {i j : Nat} (h : i ≤ j) :
    Function.Injective (fun x : M => trans (mulPDirSys ab p) i j h x) := by
  induction h with
  | refl =>
    intro x y hxy
    exact (trans_refl (mulPDirSys ab p) i x).symm.trans (hxy.trans (trans_refl (mulPDirSys ab p) i y))
  | step h ih =>
    intro x y hxy
    exact ih (hp ((mulP_trans_succ ab p h x).symm.trans (hxy.trans (mulP_trans_succ ab p h y))))

private theorem mulP_colim_inj_zero {M : Type} (ab : AbGrp M) (p : Nat)
    (hp : Function.Injective (nsmul ab p)) :
    Function.Injective (fun x : M => colimIn (mulPDirSys ab p) 0 x) := by
  intro x y h
  obtain ⟨k, hx, _, hxy⟩ := (colim_eq_iff (mulPDirSys ab p) 0 0 x y).1 h
  exact mulP_trans_inj ab p hp hx hxy

private theorem mulP_colim_trivial {M : Type} (ab : AbGrp M) (p : Nat)
    (hzero : ∀ x, nsmul ab p x = ab.zero) (a b : Colim (mulPDirSys ab p)) : a = b := by
  refine Quot.inductionOn a (fun ⟨i, x⟩ => Quot.inductionOn b (fun ⟨j, y⟩ => ?_))
  have hi := Nat.le_max_left i j
  have hj := Nat.le_max_right i j
  refine (colim_eq_iff (mulPDirSys ab p) i j x y).2
    ⟨max i j + 1, Nat.le_succ_of_le hi, Nat.le_succ_of_le hj, ?_⟩
  exact (mulP_trans_succ ab p hi x).trans
    ((hzero _).trans ((hzero _).symm.trans (mulP_trans_succ ab p hj y).symm))

private theorem iterFn_apply {X : Type} (f : X → X) (k : Nat) (x : X) :
    iterFn f k (f x) = iterFn f (k + 1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

private theorem mulP_colim_properties {M : Type} (ab : AbGrp M) (p : Nat)
    (hp : Function.Injective (nsmul ab p)) :
    ∃ mulP : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p),
      (∀ i m, mulP (colimIn (mulPDirSys ab p) i m) =
        colimIn (mulPDirSys ab p) i (nsmul ab p m)) ∧
      Function.Injective mulP ∧ Function.Surjective mulP ∧
      (∀ z, ∃ (k : Nat) (m : M), iterFn mulP k z = colimIn (mulPDirSys ab p) 0 m) := by
  let D := mulPDirSys ab p
  let mulP : Colim D → Colim D :=
    Quot.lift (fun a => colimIn D a.1 (nsmul ab p a.2)) (by
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, hi, hj, h⟩
      exact (colim_eq_iff D i j _ _).2 ⟨k, hi, hj,
        (mulP_trans_comm ab p hi x).trans
          ((congrArg (nsmul ab p) h).trans (mulP_trans_comm ab p hj y).symm)⟩)
  have lower (i : Nat) (x : M) : mulP (colimIn D (i + 1) x) = colimIn D i x := by
    change colimIn D (i + 1) (nsmul ab p x) = colimIn D i x
    have hstep : trans D i (i + 1) (Nat.le_succ i) x = nsmul ab p x :=
      (mulP_trans_succ ab p (Nat.le_refl i) x).trans
        (congrArg (nsmul ab p) (trans_refl D i x))
    exact (congrArg (colimIn D (i + 1)) hstep.symm).trans (colim_push D (Nat.le_succ i) x).symm
  refine ⟨mulP, (fun _ _ => rfl), ?_, ?_, ?_⟩
  · intro a b
    refine Quot.inductionOn a (fun ⟨i, x⟩ => Quot.inductionOn b (fun ⟨j, y⟩ => ?_))
    intro h
    obtain ⟨k, hi, hj, hxy⟩ := (colim_eq_iff D i j (nsmul ab p x) (nsmul ab p y)).1 h
    exact (colim_eq_iff D i j x y).2 ⟨k, hi, hj, hp
      ((mulP_trans_comm ab p hi x).symm.trans (hxy.trans (mulP_trans_comm ab p hj y)))⟩
  · intro z
    exact Quot.inductionOn z (fun ⟨i, x⟩ => ⟨colimIn D (i + 1) x, lower i x⟩)
  · have lower_to_zero (i : Nat) (x : M) :
        iterFn mulP i (colimIn D i x) = colimIn D 0 x := by
      induction i with
      | zero => rfl
      | succ i ih => rw [← iterFn_apply, lower i x, ih]
    intro z
    exact Quot.inductionOn z (fun ⟨i, x⟩ => ⟨i, x, lower_to_zero i x⟩)

private theorem mem_of_le {G : Type} {gG : Grp G} (S : NormalDescSystem gG)
    {i j : Nat} (h : i ≤ j) {g : G} (hg : S.mem j g) : S.mem i g := by
  induction h with
  | refl => exact hg
  | step _ ih => exact ih (S.desc _ hg)

private theorem grp_inv_inv {G : Type} (gG : Grp G) (g : G) :
    gG.inv (gG.inv g) = g := by
  calc
    _ = gG.mul (gG.inv (gG.inv g)) gG.one := (gG.mul_one _).symm
    _ = gG.mul (gG.inv (gG.inv g)) (gG.mul (gG.inv g) g) := by rw [gG.inv_mul]
    _ = g := by rw [← gG.mul_assoc, gG.inv_mul, gG.one_mul]

private theorem smooth_submod {G M : Type} {gG : Grp G} (mM : GMod gG M)
    (S : NormalDescSystem gG) : IsGSubmod mM (IsSmooth mM S) := by
  refine ⟨⟨0, fun h _ => mM.act_zero h⟩, ?_, ?_, ?_⟩
  · rintro x y ⟨i, hx⟩ ⟨j, hy⟩
    refine ⟨max i j, fun h hh => ?_⟩
    rw [mM.act_add, hx h (mem_of_le S (Nat.le_max_left i j) hh),
      hy h (mem_of_le S (Nat.le_max_right i j) hh)]
  · rintro x ⟨i, hx⟩
    exact ⟨i, fun h hh => (mM.act_neg h x).trans (congrArg mM.ab.neg (hx h hh))⟩
  · rintro g x ⟨i, hx⟩
    refine ⟨i, fun h hh => ?_⟩
    have hh' : S.mem i (gG.mul (gG.mul (gG.inv g) h) g) := by
      simpa only [grp_inv_inv] using S.normal i (gG.inv g) hh
    have hc : gG.mul g (gG.mul (gG.mul (gG.inv g) h) g) = gG.mul h g := by
      rw [← gG.mul_assoc, ← gG.mul_assoc g (gG.inv g) h, gG.mul_inv, gG.one_mul]
    rw [← mM.act_mul h g x, ← hc, mM.act_mul g, hx _ hh']

private theorem smooth_map {G M N : Type} {gG : Grp G} {mM : GMod gG M}
    {mN : GMod gG N} (S : NormalDescSystem gG) (f : GModHom mM mN) {x : M} :
    IsSmooth mM S x → IsSmooth mN S (f.toFun x) := by
  rintro ⟨i, hx⟩
  exact ⟨i, fun h hh => (f.map_act h x).symm.trans (congrArg f.toFun (hx h hh))⟩

private theorem smooth_iff_of_injective {G M N : Type} {gG : Grp G} {mM : GMod gG M}
    {mN : GMod gG N} (S : NormalDescSystem gG) (f : GModHom mM mN)
    (hf : Function.Injective f.toFun) (x : M) :
    IsSmooth mM S x ↔ IsSmooth mN S (f.toFun x) := by
  refine ⟨smooth_map S f, ?_⟩
  rintro ⟨i, hx⟩
  exact ⟨i, fun h hh => hf ((f.map_act h x).trans (hx h hh))⟩

private theorem smooth_cofinal {G M : Type} {gG : Grp G} (mM : GMod gG M)
    (S T : NormalDescSystem gG) (hST : CofinalSystems S T) (x : M) :
    IsSmooth mM S x ↔ IsSmooth mM T x := by
  constructor
  · rintro ⟨i, hx⟩
    obtain ⟨j, hj⟩ := hST.1 i
    exact ⟨j, fun h hh => hx h (hj h hh)⟩
  · rintro ⟨j, hx⟩
    obtain ⟨i, hi⟩ := hST.2 j
    exact ⟨i, fun h hh => hx h (hi h hh)⟩

private theorem res_hom_one {M : Type} (ab : AbGrp M) (p : Nat) (f : SubgroupZHom ab) :
    (resZHom ab p f).toFun 1 = nsmul ab p (f.toFun 1) := by
  change f.toFun ((p : Int) * 1) = _
  rw [Int.mul_one]
  induction p with
  | zero =>
    have h := congrArg (fun a => ab.add a (ab.neg (f.toFun 0))) (f.map_add 0 0)
    change ab.add (f.toFun 0) (ab.neg (f.toFun 0)) =
      ab.add (ab.add (f.toFun 0) (f.toFun 0)) (ab.neg (f.toFun 0)) at h
    change f.toFun 0 = ab.zero
    simpa only [ab.add_assoc, ab.add_neg, ab.add_comm _ ab.zero, ab.zero_add] using h.symm
  | succ p ih =>
    change f.toFun ((p + 1 : Nat) : Int) = ab.add (nsmul ab p (f.toFun 1)) (f.toFun 1)
    rw [Int.natCast_succ, f.map_add, ih]

private theorem int_nsmul (p : Nat) (m : Int) : nsmul intAb p m = (p : Int) * m := by
  induction p with
  | zero => exact (Int.zero_mul m).symm
  | succ p ih =>
    change nsmul intAb p m + m = ((p + 1 : Nat) : Int) * m
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

private theorem int_nsmul_inj (p : Nat) (hp : 2 ≤ p) : Function.Injective (nsmul intAb p) := by
  intro a b hab
  rw [int_nsmul, int_nsmul] at hab
  exact Int.eq_of_mul_eq_mul_left (by omega) hab

private theorem fin_nsmul_val (p : Nat) (hp : 0 < p) (n : Nat) (a : Fin p) :
    (nsmul (finModAb p hp) n a).val = (n * a.val) % p := by
  induction n with
  | zero => simp [nsmul, finModAb]
  | succ n ih =>
    change ((nsmul (finModAb p hp) n a).val + a.val) % p = ((n + 1) * a.val) % p
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

private theorem fin_nsmul_zero (p : Nat) (hp : 0 < p) (a : Fin p) :
    nsmul (finModAb p hp) p a = (finModAb p hp).zero := by
  apply Fin.ext
  change (nsmul (finModAb p hp) p a).val = 0
  rw [fin_nsmul_val, Nat.mul_mod_right]

theorem OMA.solution : type_of% @OMA.S_mo_321546.main := by
  refine ⟨?_, ⟨?_, colim_cofinal⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G M gG mM S
    refine ⟨smooth_submod mM S, ?_, ?_⟩
    · intro N mN f hn n
      exact smooth_map S f (hn n)
    · intro A B C mA mB mC f g hf hfg
      have hSmooth (a : A) := smooth_iff_of_injective S f (fun _ _ h => hf _ _ h) a
      refine ⟨hSmooth, ?_⟩
      intro b hb
      constructor
      · intro h
        obtain ⟨a, ha⟩ := (hfg b).1 h
        exact ⟨a, (hSmooth a).2 (ha.symm ▸ hb), ha⟩
      · rintro ⟨a, _, ha⟩
        exact (hfg b).2 ⟨a, ha⟩
  · intro G M gG mM S T h m
    exact smooth_cofinal mM S T h m
  · intro M ab p f
    exact res_hom_one ab p f
  · intro M ab p hp
    exact mulP_colim_trivial ab p hp
  · intro M ab p h
    have hp : Function.Injective (nsmul ab p) := fun _ _ hxy => h _ _ hxy
    exact ⟨fun _ _ hab => mulP_colim_inj_zero ab p hp hab, mulP_colim_properties ab p hp⟩
  · intro p hp
    have hinj := mulP_colim_inj_zero intAb p (int_nsmul_inj p hp)
    refine ⟨(fun _ _ h => hinj h), (fun h => ?_), ?_⟩
    · exact (by omega : (1 : Int) ≠ 0) (hinj h)
    · exact mulP_colim_trivial (finModAb p (by omega)) p (fin_nsmul_zero p (by omega))
