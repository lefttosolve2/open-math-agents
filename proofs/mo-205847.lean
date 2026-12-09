import OMAStatements.S_mo_205847

namespace MO205847Proof

open OMA.S_mo_205847

noncomputable section

open Classical

private lemma continuous_of_empty {α β : Type} {tα : TopologicalSpace α} {tβ : TopologicalSpace β}
    (h : α → False) (f : α → β) : @Continuous α β tα tβ f :=
  (@continuous_def α β tα tβ f).mpr fun s _ => by
    have : f ⁻¹' s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ => h x
    rw [this]
    exact @isOpen_empty α tα

private lemma isQuotientMap_of_empty {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    (_hα : α → False) (hβ : β → False) (f : α → β) : Topology.IsQuotientMap f := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun U => ?_⟩, fun y => (hβ y).elim⟩
  have hU : U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y _ => hβ y
  subst hU
  exact ⟨fun _ => show IsOpen (f ⁻¹' (∅ : Set β)) from isOpen_empty, fun _ => isOpen_empty⟩

/-! ### Part 1: Basic `UnitInterval` and `Fin d → ℕ` arithmetic -/

private lemma maxLen_comm (a b : UnitInterval) : maxLen a b = maxLen b a :=
  Subtype.ext (max_comm a.1 b.1)

private lemma maxLen_assoc (a b c : UnitInterval) :
    maxLen (maxLen a b) c = maxLen a (maxLen b c) :=
  Subtype.ext (max_assoc a.1 b.1 c.1)

private lemma maxLen_zero_left (a : UnitInterval) : maxLen zeroLen a = a :=
  Subtype.ext (max_eq_right a.2.1)

private lemma maxLen_zero_right (a : UnitInterval) : maxLen a zeroLen = a :=
  Subtype.ext (max_eq_left a.2.1)

private lemma maxLen_one_left (a : UnitInterval) : maxLen oneLen a = oneLen :=
  Subtype.ext (max_eq_left a.2.2)

private lemma maxLen_one_right (a : UnitInterval) : maxLen a oneLen = oneLen :=
  Subtype.ext (max_eq_right a.2.2)

private lemma continuous_maxLen :
    Continuous (fun p : UnitInterval × UnitInterval => maxLen p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.comp continuous_fst).max
    (continuous_subtype_val.comp continuous_snd)

private lemma maxLen_eq_zero_iff (a b : UnitInterval) :
    maxLen a b = zeroLen ↔ a = zeroLen ∧ b = zeroLen := by
  constructor
  · intro h
    have hv : max a.1 b.1 = 0 := congrArg Subtype.val h
    have ha : a.1 ≤ 0 := le_trans (le_max_left a.1 b.1) (le_of_eq hv)
    have hb : b.1 ≤ 0 := le_trans (le_max_right a.1 b.1) (le_of_eq hv)
    exact ⟨Subtype.ext (le_antisymm ha a.2.1), Subtype.ext (le_antisymm hb b.2.1)⟩
  · rintro ⟨rfl, rfl⟩
    exact maxLen_zero_left zeroLen

private lemma maxLen_eq_one_iff (a b : UnitInterval) :
    maxLen a b = oneLen ↔ a = oneLen ∨ b = oneLen := by
  constructor
  · intro h
    have hv : max a.1 b.1 = 1 := congrArg Subtype.val h
    rcases max_choice a.1 b.1 with hm | hm
    · exact Or.inl (Subtype.ext (hm.symm.trans hv))
    · exact Or.inr (Subtype.ext (hm.symm.trans hv))
  · rintro (rfl | rfl)
    · exact maxLen_one_left b
    · exact maxLen_one_right a

private lemma vec_le_sub_eq_zero {d : ℕ} {p q : Fin d → ℕ} :
    (p ≤ q ∧ q - p = 0) ↔ q = p := by
  constructor
  · rintro ⟨hle, hsub⟩
    funext i
    have h1 : p i ≤ q i := hle i
    have h2 : q i - p i = 0 := by simpa only [Pi.sub_apply, Pi.zero_apply] using congrFun hsub i
    omega
  · rintro rfl
    exact ⟨le_rfl, funext fun i => Nat.sub_self (q i)⟩

private lemma vec_le_sub_eq {d : ℕ} {p₁ p₂ q : Fin d → ℕ} :
    (p₁ ≤ q ∧ q - p₁ = p₂) ↔ q = p₁ + p₂ := by
  constructor
  · rintro ⟨hle, hsub⟩
    funext i
    have h1 : p₁ i ≤ q i := hle i
    have h2 : q i - p₁ i = p₂ i := by simpa only [Pi.sub_apply] using congrFun hsub i
    simp only [Pi.add_apply]
    omega
  · rintro rfl
    refine ⟨fun i => Nat.le_add_right (p₁ i) (p₂ i), funext fun i => ?_⟩
    simp only [Pi.sub_apply, Pi.add_apply]
    omega

private lemma vec_le_sub_le {d : ℕ} {p₁ p₂ q : Fin d → ℕ} :
    (p₁ ≤ q ∧ p₂ ≤ q - p₁) ↔ p₁ + p₂ ≤ q := by
  constructor
  · rintro ⟨h1, h2⟩ i
    have hi1 : p₁ i ≤ q i := h1 i
    have hi2 : p₂ i ≤ q i - p₁ i := by simpa only [Pi.sub_apply] using h2 i
    simp only [Pi.add_apply]
    omega
  · intro h
    refine ⟨fun i => le_trans (Nat.le_add_right (p₁ i) (p₂ i)) (h i), fun i => ?_⟩
    have hi : p₁ i + p₂ i ≤ q i := by simpa only [Pi.add_apply] using h i
    simp only [Pi.sub_apply]
    omega

private lemma vec_sub_sub {d : ℕ} (q p₁ p₂ : Fin d → ℕ) :
    (q - p₁) - p₂ = q - (p₁ + p₂) := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply]
  omega

private lemma vec_add_ne_zero_left {d : ℕ} {a b : Fin d → ℕ} (ha : a ≠ 0) : a + b ≠ 0 := by
  intro h
  apply ha
  funext i
  have hi : a i + b i = 0 := by simpa only [Pi.add_apply, Pi.zero_apply] using congrFun h i
  simp only [Pi.zero_apply]
  omega

private lemma vec_add_ne_zero_right {d : ℕ} {a b : Fin d → ℕ} (hb : b ≠ 0) : a + b ≠ 0 := by
  intro h
  apply hb
  funext i
  have hi : a i + b i = 0 := by simpa only [Pi.add_apply, Pi.zero_apply] using congrFun h i
  simp only [Pi.zero_apply]
  omega

/-! ### Part 2: Unary topological operads and their Boardman-Vogt tensor product -/

private instance : TopologicalSpace PEmpty := ⊥

/-- Carrier of the unary operad associated to a topological monoid `M`. -/
private abbrev UnaryOp (M : Type) : ℕ → Type
  | 1 => M
  | _ => PEmpty

private abbrev unaryTop (M : Type) [TopologicalSpace M] : ∀ n, TopologicalSpace (UnaryOp M n)
  | 1 => inferInstance
  | 0 => ⊥
  | _ + 2 => ⊥

private def unaryAct {M : Type} : ∀ {n : ℕ}, UnaryOp M n → Equiv.Perm (Fin n) → UnaryOp M n
  | 1, x, _ => x
  | 0, x, _ => PEmpty.elim x
  | _ + 2, x, _ => PEmpty.elim x

private def unaryPcomp {M : Type} [Monoid M] :
    ∀ {m n : ℕ}, Fin (m + 1) → UnaryOp M (m + 1) → UnaryOp M n → UnaryOp M (m + n)
  | 0, 1, _, x, y => x * y
  | 0, 0, _, _, y => PEmpty.elim y
  | 0, _ + 2, _, _, y => PEmpty.elim y
  | _ + 1, _, _, x, _ => PEmpty.elim x

/-- Any topological monoid `M` yields a symmetric topological operad concentrated in arity `1`. -/
private abbrev unaryOperad (M : Type) [Monoid M] [TopologicalSpace M] [ContinuousMul M] :
    TopOperad where
  op := UnaryOp M
  top := unaryTop M
  unit := (1 : M)
  act := unaryAct
  pcomp := unaryPcomp
  act_one := by
    intro n x
    cases n with
    | zero => exact PEmpty.elim x
    | succ n =>
        cases n with
        | zero => rfl
        | succ n => exact PEmpty.elim x
  act_mul := by
    intro n x σ τ
    cases n with
    | zero => exact PEmpty.elim x
    | succ n =>
        cases n with
        | zero => rfl
        | succ n => exact PEmpty.elim x
  continuous_act := by
    intro n σ
    cases n with
    | zero => exact continuous_of_empty PEmpty.elim _
    | succ n =>
        cases n with
        | zero => exact continuous_id
        | succ n => exact continuous_of_empty PEmpty.elim _
  continuous_pcomp := by
    intro m n i
    cases m with
    | zero =>
        cases n with
        | zero => exact continuous_of_empty (fun p => PEmpty.elim p.2) _
        | succ n =>
            cases n with
            | zero =>
                change Continuous (fun p : M × M => p.1 * p.2)
                exact continuous_mul
            | succ n => exact continuous_of_empty (fun p => PEmpty.elim p.2) _
    | succ m =>
        let _ : TopologicalSpace (UnaryOp M n) := unaryTop M n
        let _ : TopologicalSpace (UnaryOp M (m + 1 + n)) := unaryTop M (m + 1 + n)
        exact continuous_of_empty (fun p => PEmpty.elim p.1) _
  pcomp_unit_left := by
    intro n x
    cases n with
    | zero => exact PEmpty.elim x
    | succ n =>
        cases n with
        | zero => exact one_mul x
        | succ n => exact PEmpty.elim x
  pcomp_unit_right := by
    intro m i x
    cases m with
    | zero => exact mul_one x
    | succ m => exact PEmpty.elim x
  pcomp_seq_assoc := by
    intro k m n i j x y z
    cases k with
    | zero =>
        cases m with
        | zero =>
            cases n with
            | zero => exact PEmpty.elim z
            | succ n =>
                cases n with
                | zero => exact mul_assoc x y z
                | succ n => exact PEmpty.elim z
        | succ m => exact PEmpty.elim y
    | succ k => exact PEmpty.elim x
  pcomp_par_assoc := by
    intro k m n i j h x y z
    exact PEmpty.elim x
  pcomp_equiv := by
    intro m n i σ τ x y π _
    cases m with
    | zero =>
        cases n with
        | zero => exact PEmpty.elim y
        | succ n =>
            cases n with
            | zero => rfl
            | succ n => exact PEmpty.elim y
    | succ m => exact PEmpty.elim x

private lemma plugAll_one_one (R : TopOperad) (p q : R.op 1) :
    plugAll R p q = R.pcomp (0 : Fin 1) p q := rfl

private lemma fin1_perm_eq_one (σ : Equiv.Perm (Fin 1)) : σ = 1 :=
  Subsingleton.elim σ 1

private lemma topOperadHom_ext {P Q : TopOperad} {f g : TopOperadHom P Q}
    (h : ∀ n x, f.map n x = g.map n x) : f = g := by
  cases f; cases g
  have hm : _ = _ := funext₂ h
  subst hm
  rfl

private def unaryMapOfFun {M : Type} {F : ℕ → Type} (e : M → F 1) : ∀ n, UnaryOp M n → F n
  | 1, x => e x
  | 0, x => PEmpty.elim x
  | _ + 2, x => PEmpty.elim x

private def unaryHomOfMulHom {M N : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [Monoid N] [TopologicalSpace N] [ContinuousMul N]
    (e : M →* N) (he : Continuous e) :
    TopOperadHom (unaryOperad M) (unaryOperad N) where
  map := unaryMapOfFun (F := UnaryOp N) e
  continuous_map := fun n => match n with
    | 1 => he
    | 0 => continuous_of_empty PEmpty.elim _
    | _ + 2 => continuous_of_empty PEmpty.elim _
  map_unit := e.map_one
  map_act := by
    intro n x σ
    cases n with
    | zero => exact PEmpty.elim x
    | succ n =>
        cases n with
        | zero => rfl
        | succ n => exact PEmpty.elim x
  map_pcomp := by
    intro m n i x y
    cases m with
    | zero =>
        cases n with
        | zero => exact PEmpty.elim y
        | succ n =>
            cases n with
            | zero => exact e.map_mul x y
            | succ n => exact PEmpty.elim y
    | succ m => exact PEmpty.elim x

private def unaryIsoOfMulEquiv {M N : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [Monoid N] [TopologicalSpace N] [ContinuousMul N]
    (e : M ≃* N) (h1 : Continuous e) (h2 : Continuous e.symm) :
    TopOperadIso (unaryOperad M) (unaryOperad N) where
  toHom := unaryHomOfMulHom e.toMonoidHom h1
  invHom := unaryHomOfMulHom e.symm.toMonoidHom h2
  left_inv := by
    intro n x
    cases n with
    | zero => exact PEmpty.elim x
    | succ n =>
        cases n with
        | zero => exact e.symm_apply_apply x
        | succ n => exact PEmpty.elim x
  right_inv := by
    intro n y
    cases n with
    | zero => exact PEmpty.elim y
    | succ n =>
        cases n with
        | zero => exact e.apply_symm_apply y
        | succ n => exact PEmpty.elim y

private lemma isBVTensor_of_iso {P Q T T' : TopOperad}
    (hT : IsBVTensor P Q T) (iso : TopOperadIso T T') : IsBVTensor P Q T' := by
  rcases hT.exists_univ with ⟨iP, iQ, hint, huniv⟩
  let compHom : ∀ {A B C : TopOperad}, TopOperadHom B C → TopOperadHom A B → TopOperadHom A C :=
    fun {A B C} g f =>
      { map := fun n x => g.map n (f.map n x)
        continuous_map := fun n => by
          let := A.top n; let := B.top n; let := C.top n
          exact (g.continuous_map n).comp (f.continuous_map n)
        map_unit := by rw [f.map_unit, g.map_unit]
        map_act := fun x σ => by rw [f.map_act, g.map_act]
        map_pcomp := fun i x y => by rw [f.map_pcomp, g.map_pcomp] }
  let iP' := compHom iso.toHom iP
  let iQ' := compHom iso.toHom iQ
  refine ⟨⟨iP', iQ', ?_, ?_⟩⟩
  · intro m n p q
    have hplug : ∀ (R S : TopOperad) (φ : TopOperadHom R S) {a b k : ℕ}
        (u : R.op (a + b)) (v : R.op k),
        φ.map (a * k + b) (plugAllAux R v a b u) =
          plugAllAux S (φ.map k v) a b (φ.map (a + b) u) := by
      intro R S φ a
      induction a with
      | zero =>
          intro b k u v
          simp only [plugAllAux]
          have hcast : ∀ {r s : ℕ} (heq : r = s) (w : R.op r),
              φ.map s (@Eq.rec ℕ r (fun t _ => R.op t) w s heq) =
                @Eq.rec ℕ r (fun t _ => S.op t) (φ.map r w) s heq := by
            intro r s heq w; subst heq; rfl
          exact hcast _ u
      | succ a ih =>
          intro b k u v
          simp only [plugAllAux]
          have hcast : ∀ {r s : ℕ} (heq : r = s) (w : R.op r),
              φ.map s (@Eq.rec ℕ r (fun t _ => R.op t) w s heq) =
                @Eq.rec ℕ r (fun t _ => S.op t) (φ.map r w) s heq := by
            intro r s heq w; subst heq; rfl
          rw [hcast, ih, hcast, φ.map_pcomp, hcast]
    have h1 := congrArg (iso.toHom.map (m * n)) (hint m n p q)
    simp only [plugAll] at h1 ⊢
    have hp1 := hplug T T' iso.toHom (a := m) (b := 0) (k := n) (iP.map m p) (iQ.map n q)
    have hp2 := hplug T T' iso.toHom (a := n) (b := 0) (k := m) (iQ.map n q) (iP.map m p)
    change iso.toHom.map (m * n + 0) (plugAllAux T (iQ.map n q) m 0 (iP.map m p)) = _ at h1
    rw [hp1, iso.toHom.map_act] at h1
    have hcast : ∀ {r s : ℕ} (heq : r = s) (w : T.op r),
        iso.toHom.map s (@Eq.rec ℕ r (fun t _ => T.op t) w s heq) =
          @Eq.rec ℕ r (fun t _ => T'.op t) (iso.toHom.map r w) s heq := by
      intro r s heq w; subst heq; rfl
    rw [hcast (Nat.mul_comm n m)] at h1
    change _ = T'.act (Nat.mul_comm n m ▸
      iso.toHom.map (n * m + 0) (plugAllAux T (iP.map m p) n 0 (iQ.map n q))) _ at h1
    rw [hp2] at h1
    exact h1
  · intro R f g hfg
    rcases huniv R f g hfg with ⟨h, ⟨hP, hQ⟩, huniq⟩
    refine ⟨compHom h iso.invHom, ⟨?_, ?_⟩, ?_⟩
    · intro n x; change h.map n (iso.invHom.map n (iso.toHom.map n (iP.map n x))) = f.map n x
      rw [iso.left_inv, hP]
    · intro n y; change h.map n (iso.invHom.map n (iso.toHom.map n (iQ.map n y))) = g.map n y
      rw [iso.left_inv, hQ]
    · intro h' ⟨h'P, h'Q⟩
      have heq : compHom h' iso.toHom = h := huniq (compHom h' iso.toHom) ⟨h'P, h'Q⟩
      apply topOperadHom_ext
      intro n z
      have hz := congrArg (fun φ : TopOperadHom T R => φ.map n (iso.invHom.map n z)) heq
      change h'.map n (iso.toHom.map n (iso.invHom.map n z)) = h.map n (iso.invHom.map n z) at hz
      rw [iso.right_inv] at hz
      exact hz

/-- For any two topological monoids `M, N`, the Boardman-Vogt tensor product of their unary
operads is the unary operad of the product monoid `M × N`. -/
private lemma isBVTensor_unary (M N : Type)
    [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [Monoid N] [TopologicalSpace N] [ContinuousMul N] :
    IsBVTensor (unaryOperad M) (unaryOperad N) (unaryOperad (M × N)) := by
  let iP : TopOperadHom (unaryOperad M) (unaryOperad (M × N)) :=
    unaryHomOfMulHom (MonoidHom.inl M N) (continuous_id.prodMk continuous_const)
  let iQ : TopOperadHom (unaryOperad N) (unaryOperad (M × N)) :=
    unaryHomOfMulHom (MonoidHom.inr M N) (continuous_const.prodMk continuous_id)
  refine ⟨⟨iP, iQ, ?_, ?_⟩⟩
  · intro m n p q
    cases m with
    | zero => exact PEmpty.elim p
    | succ m =>
        cases m with
        | zero =>
            cases n with
            | zero => exact PEmpty.elim q
            | succ n =>
                cases n with
                | zero =>
                    change (p, (1 : N)) * ((1 : M), q) = ((1 : M), q) * (p, (1 : N))
                    simp [Prod.mul_def]
                | succ n => exact PEmpty.elim q
        | succ m => exact PEmpty.elim p
  · intro R f g hfg
    have hcomm : ∀ (x : M) (y : N),
        R.pcomp (0 : Fin 1) (f.map 1 x) (g.map 1 y) =
          R.pcomp (0 : Fin 1) (g.map 1 y) (f.map 1 x) := by
      intro x y
      have h := hfg 1 1 x y
      rw [plugAll_one_one, plugAll_one_one, fin1_perm_eq_one (transposePerm 1 1), R.act_one] at h
      exact h
    let hmap : ∀ n, UnaryOp (M × N) n → R.op n :=
      unaryMapOfFun (F := R.op) (fun p => R.pcomp (0 : Fin 1) (f.map 1 p.1) (g.map 1 p.2))
    let h : TopOperadHom (unaryOperad (M × N)) R :=
      { map := hmap
        continuous_map := fun n => match n with
          | 1 => by
              let _ := R.top 1
              have hf : Continuous (f.map 1) := f.continuous_map 1
              have hg : Continuous (g.map 1) := g.continuous_map 1
              have hc : Continuous (fun p : R.op 1 × R.op 1 => R.pcomp (0 : Fin 1) p.1 p.2) :=
                R.continuous_pcomp (0 : Fin 1)
              exact hc.comp ((hf.comp continuous_fst).prodMk (hg.comp continuous_snd))
          | 0 => by
              let _ := R.top 0
              exact continuous_of_empty PEmpty.elim _
          | k + 2 => by
              let _ := R.top (k + 2)
              exact continuous_of_empty PEmpty.elim _
        map_unit := by
          change R.pcomp (0 : Fin 1) (f.map 1 (1 : M)) (g.map 1 (1 : N)) = R.unit
          rw [show (1 : M) = (unaryOperad M).unit from rfl,
            show (1 : N) = (unaryOperad N).unit from rfl,
            f.map_unit, g.map_unit, R.pcomp_unit_right]
        map_act := by
          intro n x σ
          cases n with
          | zero => exact PEmpty.elim x
          | succ n =>
              cases n with
              | zero =>
                  rw [fin1_perm_eq_one σ, R.act_one]
                  rfl
              | succ n => exact PEmpty.elim x
        map_pcomp := by
          intro m n i x y
          cases m with
          | zero =>
              cases n with
              | zero => exact PEmpty.elim y
              | succ n =>
                  cases n with
                  | zero =>
                      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
                      subst hi
                      change R.pcomp (0 : Fin 1) (f.map 1 (x.1 * y.1)) (g.map 1 (x.2 * y.2)) =
                        R.pcomp (0 : Fin 1) (R.pcomp (0 : Fin 1) (f.map 1 x.1) (g.map 1 x.2))
                          (R.pcomp (0 : Fin 1) (f.map 1 y.1) (g.map 1 y.2))
                      have hfm : f.map 1 (x.1 * y.1) =
                          R.pcomp (0 : Fin 1) (f.map 1 x.1) (f.map 1 y.1) :=
                        f.map_pcomp (m := 0) (n := 1) (0 : Fin 1) x.1 y.1
                      have hgm : g.map 1 (x.2 * y.2) =
                          R.pcomp (0 : Fin 1) (g.map 1 x.2) (g.map 1 y.2) :=
                        g.map_pcomp (m := 0) (n := 1) (0 : Fin 1) x.2 y.2
                      have hassoc : ∀ a b c : R.op 1,
                          R.pcomp (0 : Fin 1) (R.pcomp (0 : Fin 1) a b) c =
                            R.pcomp (0 : Fin 1) a (R.pcomp (0 : Fin 1) b c) :=
                        fun a b c => R.pcomp_seq_assoc (0 : Fin 1) (0 : Fin 1) a b c
                      rw [hfm, hgm, hassoc, hassoc, ← hassoc (f.map 1 y.1),
                        hcomm y.1 x.2, hassoc]
                  | succ n => exact PEmpty.elim y
          | succ m => exact PEmpty.elim x }
    refine ⟨h, ⟨?_, ?_⟩, ?_⟩
    · intro n x
      cases n with
      | zero => exact PEmpty.elim x
      | succ n =>
          cases n with
          | zero =>
              change R.pcomp (0 : Fin 1) (f.map 1 x) (g.map 1 (unaryOperad N).unit) = f.map 1 x
              rw [g.map_unit, R.pcomp_unit_right]
          | succ n => exact PEmpty.elim x
    · intro n y
      cases n with
      | zero => exact PEmpty.elim y
      | succ n =>
          cases n with
          | zero =>
              change R.pcomp (0 : Fin 1) (f.map 1 (unaryOperad M).unit) (g.map 1 y) = g.map 1 y
              rw [f.map_unit, R.pcomp_unit_left]
          | succ n => exact PEmpty.elim y
    · intro h' ⟨h'P, h'Q⟩
      apply topOperadHom_ext
      intro n z
      cases n with
      | zero => exact PEmpty.elim z
      | succ n =>
          cases n with
          | zero =>
              change h'.map 1 z = R.pcomp (0 : Fin 1) (f.map 1 z.1) (g.map 1 z.2)
              have hz : (z : M × N) = (z.1, (1 : N)) * ((1 : M), z.2) :=
                Prod.ext (mul_one z.1).symm (one_mul z.2).symm
              have hm := h'.map_pcomp (m := 0) (n := 1) (0 : Fin 1)
                ((z.1, (1 : N)) : M × N) (((1 : M), z.2) : M × N)
              change h'.map 1 ((z.1, (1 : N)) * ((1 : M), z.2)) =
                R.pcomp (0 : Fin 1) (h'.map 1 (iP.map 1 z.1)) (h'.map 1 (iQ.map 1 z.2)) at hm
              rw [← hz, h'P 1 z.1, h'Q 1 z.2] at hm
              exact hm
          | succ n => exact PEmpty.elim z

/-! ### Part 3: The discrete monoids `MVec d = (Fin d → ℕ, +, 0)` and their `W`-model `WMon d` -/

/-- Discrete additive monoid `Fin d → ℕ` written multiplicatively. -/
private structure MVec (d : ℕ) : Type where
  val : Fin d → ℕ
  deriving DecidableEq

private instance (d : ℕ) : Monoid (MVec d) where
  one := ⟨0⟩
  mul a b := ⟨a.val + b.val⟩
  mul_assoc a b c := congrArg MVec.mk (add_assoc a.val b.val c.val)
  one_mul a := congrArg MVec.mk (zero_add a.val)
  mul_one a := congrArg MVec.mk (add_zero a.val)

private instance (d : ℕ) : TopologicalSpace (MVec d) := ⊥
private instance (d : ℕ) : DiscreteTopology (MVec d) := ⟨rfl⟩
private instance (d : ℕ) : ContinuousMul (MVec d) := ⟨continuous_of_discreteTopology⟩

private lemma labeling_arity_eq_one {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    {n : ℕ} {s : TreeShape n} (x : Labeling (unaryOperad M) s) : n = 1 := by
  induction s with
  | corolla k =>
      cases k with
      | zero => exact PEmpty.elim x
      | succ k =>
          cases k with
          | zero => rfl
          | succ k => exact PEmpty.elim x
  | graft _ s₁ s₂ ih1 ih2 =>
      rcases (x : Labeling (unaryOperad M) s₁ × UnitInterval × Labeling (unaryOperad M) s₂)
        with ⟨x₁, _, x₂⟩
      have h1 := ih1 x₁
      have h2 := ih2 x₂
      omega
  | perm _ _ ih => exact ih x

private lemma wTree_arity_eq_one {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    {n : ℕ} (t : WTree (unaryOperad M) n) : n = 1 :=
  labeling_arity_eq_one t.2

private lemma wRaw_arity_eq_one {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    {n : ℕ} (r : WRaw (unaryOperad M) n) : n = 1 := by
  cases r with
  | inl h => exact h.down
  | inr t => exact wTree_arity_eq_one t

/-- Evaluate a `Labeling` of a `MVec d`-labeled tree into `(totalSum, prefixMaxMap)`. -/
private def evalShape {d : ℕ} : ∀ {n : ℕ} (s : TreeShape n),
    Labeling (unaryOperad (MVec d)) s → (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval)
  | _, .corolla 1, m => (m.val, fun _ => zeroLen)
  | _, .corolla 0, m => PEmpty.elim m
  | _, .corolla (_ + 2), m => PEmpty.elim m
  | _, .graft _ s₁ s₂, x =>
      let ⟨x₁, l, x₂⟩ : Labeling (unaryOperad (MVec d)) s₁ × UnitInterval ×
        Labeling (unaryOperad (MVec d)) s₂ := x
      let (p₁, f₁) := evalShape s₁ x₁
      let (p₂, f₂) := evalShape s₂ x₂
      (p₁ + p₂, fun q =>
        maxLen (f₁ q)
          (maxLen (if q = p₁ then l else zeroLen)
            (if p₁ ≤ q then f₂ (q - p₁) else zeroLen)))
  | _, .perm _ s, x => evalShape s x

private def evalTree {d n : ℕ} (t : WTree (unaryOperad (MVec d)) n) :
    (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval) :=
  evalShape t.1 t.2

private def evalRaw {d n : ℕ} :
    WRaw (unaryOperad (MVec d)) n → (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval)
  | Sum.inl _ => (0, fun _ => zeroLen)
  | Sum.inr t =>
      let (p, f) := evalTree t
      (p, fun q => if q = 0 ∨ q = p then zeroLen else f q)

private def graftEval {d : ℕ}
    (e₁ : (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval)) (l : UnitInterval)
    (e₂ : (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval)) :
    (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval) :=
  (e₁.1 + e₂.1, fun q =>
    maxLen (e₁.2 q)
      (maxLen (if q = e₁.1 then l else zeroLen)
        (if e₁.1 ≤ q then e₂.2 (q - e₁.1) else zeroLen)))

private lemma evalTree_corolla {d : ℕ} (m : MVec d) :
    evalTree (wCorolla (P := unaryOperad (MVec d)) 1 m) = (m.val, fun _ => zeroLen) := rfl

private lemma evalTree_graft {d m n : ℕ} (i : Fin (m + 1))
    (t₁ : WTree (unaryOperad (MVec d)) (m + 1)) (l : UnitInterval)
    (t₂ : WTree (unaryOperad (MVec d)) n) :
    evalTree (wGraft i t₁ l t₂) = graftEval (evalTree t₁) l (evalTree t₂) := rfl

private lemma graftEval_assoc {d : ℕ}
    (e₁ e₂ e₃ : (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval)) (l₁ l₂ : UnitInterval) :
    graftEval (graftEval e₁ l₁ e₂) l₂ e₃ = graftEval e₁ l₁ (graftEval e₂ l₂ e₃) := by
  refine Prod.ext (add_assoc e₁.1 e₂.1 e₃.1) (funext fun q => ?_)
  dsimp only [graftEval]
  have hA : (if e₁.1 ≤ q then maxLen (e₂.2 (q - e₁.1))
      (maxLen (if q - e₁.1 = e₂.1 then l₂ else zeroLen)
        (if e₂.1 ≤ q - e₁.1 then e₃.2 ((q - e₁.1) - e₂.1) else zeroLen)) else zeroLen) =
      maxLen (if e₁.1 ≤ q then e₂.2 (q - e₁.1) else zeroLen)
        (maxLen (if q = e₁.1 + e₂.1 then l₂ else zeroLen)
          (if e₁.1 + e₂.1 ≤ q then e₃.2 (q - (e₁.1 + e₂.1)) else zeroLen)) := by
    by_cases h1 : e₁.1 ≤ q
    · rw [if_pos h1, if_pos h1]
      have heq1 : (q - e₁.1 = e₂.1) ↔ (q = e₁.1 + e₂.1) := by
        rw [← vec_le_sub_eq]; exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
      have heq2 : (e₂.1 ≤ q - e₁.1) ↔ (e₁.1 + e₂.1 ≤ q) := by
        rw [← vec_le_sub_le]; exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
      simp only [heq1, heq2, vec_sub_sub]
    · rw [if_neg h1, if_neg h1]
      have hne : q ≠ e₁.1 + e₂.1 := fun he => h1 (vec_le_sub_eq.mpr he).1
      have hnle : ¬ (e₁.1 + e₂.1 ≤ q) := fun hl => h1 (vec_le_sub_le.mpr hl).1
      rw [if_neg hne, if_neg hnle, maxLen_zero_left, maxLen_zero_left]
  rw [hA, maxLen_assoc, maxLen_assoc]

private lemma evalTree_cast {d m n : ℕ} (h : m = n) (t : WTree (unaryOperad (MVec d)) m) :
    evalTree (@Eq.rec ℕ m (fun k _ => WTree (unaryOperad (MVec d)) k) t n h) = evalTree t := by
  subst h; rfl

private lemma evalShape_support {d : ℕ} : ∀ {n : ℕ} (s : TreeShape n)
    (x : Labeling (unaryOperad (MVec d)) s) (q : Fin d → ℕ),
    ¬ (q ≤ (evalShape s x).1) → (evalShape s x).2 q = zeroLen
  | _, .corolla 1, _, _, _ => rfl
  | _, .corolla 0, x, _, _ => PEmpty.elim x
  | _, .corolla (_ + 2), x, _, _ => PEmpty.elim x
  | _, .graft _ s₁ s₂, x, q, hq => by
      rcases (x : Labeling (unaryOperad (MVec d)) s₁ × UnitInterval ×
        Labeling (unaryOperad (MVec d)) s₂) with ⟨x₁, l, x₂⟩
      simp only [evalShape] at hq ⊢
      set p₁ := (evalShape s₁ x₁).1
      set p₂ := (evalShape s₂ x₂).1
      have h1 : ¬ (q ≤ p₁) := fun h => hq (le_trans h (fun i => Nat.le_add_right (p₁ i) (p₂ i)))
      have hne : q ≠ p₁ := fun h => h1 (h ▸ le_rfl)
      have hf1 : (evalShape s₁ x₁).2 q = zeroLen := evalShape_support s₁ x₁ q h1
      rw [hf1, if_neg hne, maxLen_zero_left, maxLen_zero_left]
      split_ifs with hle
      · apply evalShape_support s₂ x₂ (q - p₁)
        intro h2
        apply hq
        intro i
        have hi1 : p₁ i ≤ q i := hle i
        have hi2 : q i - p₁ i ≤ p₂ i := by simpa only [Pi.sub_apply] using h2 i
        simp only [Pi.add_apply]
        omega
      · rfl
  | _, .perm _ s, x, q, hq => evalShape_support s x q hq

private lemma evalTree_wTreeRel {d n : ℕ} {t₁ t₂ : WTree (unaryOperad (MVec d)) n}
    (h : WTreeRel (unaryOperad (MVec d)) t₁ t₂) : evalTree t₁ = evalTree t₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | graft_congr i l _ _ ih1 ih2 =>
      rw [evalTree_graft, evalTree_graft, ih1, ih2]
  | perm_congr σ _ ih => exact ih
  | seq_assoc i j t₁ l₁ t₂ l₂ t₃ =>
      rw [evalTree_cast, evalTree_graft, evalTree_graft, evalTree_graft, evalTree_graft]
      exact graftEval_assoc (evalTree t₁) (evalTree t₂) (evalTree t₃) l₁ l₂
  | par_assoc i j h t₁ _ _ _ _ =>
      have := wTree_arity_eq_one t₁
      omega
  | perm_one _ => rfl
  | perm_mul _ _ _ => rfl
  | perm_corolla σ p =>
      rename_i k
      cases k with
      | zero => exact PEmpty.elim p
      | succ k =>
          cases k with
          | zero => rfl
          | succ k => exact PEmpty.elim p
  | perm_graft _ _ _ _ _ _ _ _ => rfl
  | zero_contract i p q =>
      rename_i m n
      cases m with
      | zero =>
          cases n with
          | zero => exact PEmpty.elim q
          | succ n =>
              cases n with
              | zero =>
                  rw [evalTree_graft, evalTree_corolla, evalTree_corolla, evalTree_corolla]
                  refine Prod.ext rfl (funext fun r => ?_)
                  simp only [graftEval, ite_self, maxLen_zero_left]
              | succ n => exact PEmpty.elim q
      | succ m => exact PEmpty.elim p
  | unit_mid i t₁ l₁ l₂ t₂ =>
      rw [evalTree_graft, evalTree_graft, evalTree_cast, evalTree_graft, evalTree_corolla]
      dsimp only [graftEval]
      have h0 : (1 : MVec d).val = 0 := rfl
      refine Prod.ext (by rw [h0, zero_add]) (funext fun q => ?_)
      dsimp only
      set p₁ := (evalTree t₁).1
      set f₂ := (evalTree t₂).2
      have hB : (if p₁ ≤ q then maxLen zeroLen
          (maxLen (if q - p₁ = (1 : MVec d).val then l₂ else zeroLen)
            (if (1 : MVec d).val ≤ q - p₁ then
              f₂ (q - p₁ - (1 : MVec d).val) else zeroLen))
          else zeroLen) =
          maxLen (if q = p₁ then l₂ else zeroLen)
            (if p₁ ≤ q then f₂ (q - p₁) else zeroLen) := by
        simp only [h0]
        by_cases h1 : p₁ ≤ q
        · rw [if_pos h1, if_pos h1, maxLen_zero_left]
          have h0le : (0 : Fin d → ℕ) ≤ q - p₁ := fun _ => Nat.zero_le _
          rw [if_pos h0le]
          have hsub0 : q - p₁ - 0 = q - p₁ := funext fun i => Nat.sub_zero _
          rw [hsub0]
          have heq : (q - p₁ = 0) ↔ (q = p₁) :=
            ⟨fun h => vec_le_sub_eq_zero.mp ⟨h1, h⟩, fun h => (vec_le_sub_eq_zero.mpr h).2⟩
          simp only [heq]
        · rw [if_neg h1, if_neg h1]
          have hne : q ≠ p₁ := fun he => h1 (he ▸ le_rfl)
          rw [if_neg hne, maxLen_zero_left]
      rw [hB]
      congr 1
      rw [← maxLen_assoc]
      congr 1
      by_cases hq : q = p₁
      · simp [hq]
      · simp [hq, maxLen_zero_left]

private lemma evalRaw_wRel {d n : ℕ} {r₁ r₂ : WRaw (unaryOperad (MVec d)) n}
    (h : WRel (unaryOperad (MVec d)) r₁ r₂) : evalRaw r₁ = evalRaw r₂ := by
  induction h with
  | ofTree ht =>
      simp only [evalRaw, wRawTree, evalTree_wTreeRel ht]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | unit_alone =>
      simp only [evalRaw, wRawTree, wRawId]
      rw [evalTree_corolla]
      refine Prod.ext rfl (funext fun q => ?_)
      simp only [ite_self]
  | unit_root l t =>
      have h0 : (1 : MVec d).val = 0 := rfl
      have ht : (evalTree (@Eq.rec ℕ _ (fun k _ => WTree (unaryOperad (MVec d)) k)
          (wGraft (0 : Fin 1) (wCorolla 1 (1 : MVec d)) l t) _ (Nat.zero_add _))).1 =
          (evalTree t).1 := by
        rw [evalTree_cast, evalTree_graft, evalTree_corolla]
        exact zero_add _
      refine Prod.ext ht (funext fun q => ?_)
      change (if q = 0 ∨ q = (evalTree _).1 then zeroLen else (evalTree _).2 q) =
        (if q = 0 ∨ q = (evalTree t).1 then zeroLen else (evalTree t).2 q)
      by_cases hq : q = 0 ∨ q = (evalTree t).1
      · rw [if_pos (ht.symm ▸ hq), if_pos hq]
      · rw [if_neg (ht.symm ▸ hq), if_neg hq, evalTree_cast, evalTree_graft, evalTree_corolla]
        dsimp only [graftEval]
        rw [h0, maxLen_zero_left]
        have hq0 : q ≠ 0 := fun he => hq (Or.inl he)
        have h0le : (0 : Fin d → ℕ) ≤ q := fun _ => Nat.zero_le _
        have hsub0 : q - 0 = q := funext fun i => Nat.sub_zero _
        rw [if_neg hq0, if_pos h0le, hsub0, maxLen_zero_left]
  | unit_leaf i l t =>
      set t' := wGraft i t l (wCorolla (P := unaryOperad (MVec d)) 1 (1 : MVec d))
      have ht : (evalTree t').1 = (evalTree t).1 := by
        rw [evalTree_graft, evalTree_corolla]
        exact add_zero _
      refine Prod.ext ht (funext fun q => ?_)
      change (if q = 0 ∨ q = (evalTree t').1 then zeroLen else (evalTree t').2 q) =
        (if q = 0 ∨ q = (evalTree t).1 then zeroLen else (evalTree t).2 q)
      by_cases hq : q = 0 ∨ q = (evalTree t).1
      · rw [if_pos (ht.symm ▸ hq), if_pos hq]
      · rw [if_neg (ht.symm ▸ hq), if_neg hq]
        dsimp only [t']
        rw [evalTree_graft, evalTree_corolla]
        dsimp only [graftEval]
        have hqp : q ≠ (evalTree t).1 := fun he => hq (Or.inr he)
        rw [if_neg hqp, ite_self, maxLen_zero_left, maxLen_zero_right]

/-! ### Part 4: Normal forms (`RChain` and `NormTree`) proving `evalRaw r₁ = evalRaw r₂ → WRel` -/

/-- Nonempty reduced chain of nonzero vectors separated by strictly positive edge lengths. -/
private inductive RChain (d : ℕ) : Type
  | single (m : Fin d → ℕ) (hm : m ≠ 0) : RChain d
  | cons (m : Fin d → ℕ) (hm : m ≠ 0) (l : UnitInterval) (hl : 0 < l.1) (rest : RChain d) :
      RChain d

private def rChainSum {d : ℕ} : RChain d → (Fin d → ℕ)
  | .single m _ => m
  | .cons m _ _ _ rest => m + rChainSum rest

private lemma rChainSum_ne_zero {d : ℕ} : ∀ c : RChain d, rChainSum c ≠ 0
  | .single _ hm => hm
  | .cons _ hm _ _ _ => vec_add_ne_zero_left hm

private def ofRChain {d : ℕ} : RChain d → WTree (unaryOperad (MVec d)) 1
  | .single m _ => wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩
  | .cons m _ l _ rest =>
      wGraft (0 : Fin 1) (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩) l (ofRChain rest)

private def graftRChain {d : ℕ} : RChain d → UnitInterval → RChain d → RChain d
  | .single m₁ hm₁, l, .single m₂ hm₂ =>
      if hl : 0 < l.1 then .cons m₁ hm₁ l hl (.single m₂ hm₂)
      else .single (m₁ + m₂) (vec_add_ne_zero_left hm₁)
  | .single m₁ hm₁, l, .cons m₂ hm₂ l₂ hl₂ r₂ =>
      if hl : 0 < l.1 then .cons m₁ hm₁ l hl (.cons m₂ hm₂ l₂ hl₂ r₂)
      else .cons (m₁ + m₂) (vec_add_ne_zero_left hm₁) l₂ hl₂ r₂
  | .cons m₁ hm₁ l₁ hl₁ r₁, l, c₂ =>
      .cons m₁ hm₁ l₁ hl₁ (graftRChain r₁ l c₂)

private lemma wTreeRel_graftRChain {d : ℕ} : ∀ (c₁ : RChain d) (l : UnitInterval) (c₂ : RChain d),
    WTreeRel (unaryOperad (MVec d))
      (wGraft (0 : Fin 1) (ofRChain c₁) l (ofRChain c₂))
      (ofRChain (graftRChain c₁ l c₂))
  | .single m₁ hm₁, l, .single m₂ hm₂ => by
      simp only [graftRChain]
      split_ifs with hl
      · exact WTreeRel.refl _
      · have hl0 : l = zeroLen := Subtype.ext (le_antisymm (le_of_not_gt hl) l.2.1)
        subst hl0
        exact WTreeRel.zero_contract (P := unaryOperad (MVec d)) (m := 0) (n := 1) (0 : Fin 1)
          (⟨m₁⟩ : MVec d) (⟨m₂⟩ : MVec d)
  | .single m₁ hm₁, l, .cons m₂ hm₂ l₂ hl₂ r₂ => by
      simp only [graftRChain]
      split_ifs with hl
      · exact WTreeRel.refl _
      · have hl0 : l = zeroLen := Subtype.ext (le_antisymm (le_of_not_gt hl) l.2.1)
        subst hl0
        refine WTreeRel.trans (WTreeRel.symm (WTreeRel.seq_assoc (0 : Fin 1) (0 : Fin 1)
          (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m₁⟩) zeroLen
          (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m₂⟩) l₂ (ofRChain r₂))) ?_
        exact WTreeRel.graft_congr (0 : Fin 1) l₂
          (WTreeRel.zero_contract (P := unaryOperad (MVec d)) (m := 0) (n := 1) (0 : Fin 1)
            (⟨m₁⟩ : MVec d) (⟨m₂⟩ : MVec d))
          (WTreeRel.refl _)
  | .cons m₁ hm₁ l₁ hl₁ r₁, l, c₂ => by
      simp only [graftRChain, ofRChain]
      refine WTreeRel.trans (WTreeRel.seq_assoc (0 : Fin 1) (0 : Fin 1)
        (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m₁⟩) l₁ (ofRChain r₁) l (ofRChain c₂)) ?_
      exact WTreeRel.graft_congr (0 : Fin 1) l₁ (WTreeRel.refl _)
        (wTreeRel_graftRChain r₁ l c₂)

/-- Internal normal form of a nonempty `MVec d`-labeled tree, preserving boundary edge
lengths adjacent to leading/trailing `0`-vertices. -/
private inductive NormTree (d : ℕ) : Type
  | allZero (l : UnitInterval) : NormTree d
  | someChain (lL : UnitInterval) (c : RChain d) (lR : UnitInterval) : NormTree d

private def unitCorolla (d : ℕ) : WTree (unaryOperad (MVec d)) 1 :=
  wCorolla 1 (unaryOperad (MVec d)).unit

private def ofNormTree {d : ℕ} : NormTree d → WTree (unaryOperad (MVec d)) 1
  | .allZero l => wGraft (0 : Fin 1) (unitCorolla d) l (unitCorolla d)
  | .someChain lL c lR =>
      wGraft (0 : Fin 1) (unitCorolla d) lL
        (wGraft (0 : Fin 1) (ofRChain c) lR (unitCorolla d))

private def graftNorm {d : ℕ} : NormTree d → UnitInterval → NormTree d → NormTree d
  | .allZero l₁, l, .allZero l₂ => .allZero (maxLen l₁ (maxLen l l₂))
  | .allZero l₁, l, .someChain lL c lR => .someChain (maxLen l₁ (maxLen l lL)) c lR
  | .someChain lL c lR, l, .allZero l₂ => .someChain lL c (maxLen lR (maxLen l l₂))
  | .someChain lL₁ c₁ lR₁, l, .someChain lL₂ c₂ lR₂ =>
      .someChain lL₁ (graftRChain c₁ (maxLen lR₁ (maxLen l lL₂)) c₂) lR₂

private lemma wTreeRel_unit_mid1 {d : ℕ} (t₁ t₂ : WTree (unaryOperad (MVec d)) 1)
    (l₁ l₂ : UnitInterval) :
    WTreeRel (unaryOperad (MVec d))
      (wGraft (0 : Fin 1) t₁ l₁ (wGraft (0 : Fin 1) (unitCorolla d) l₂ t₂))
      (wGraft (0 : Fin 1) t₁ (maxLen l₁ l₂) t₂) :=
  WTreeRel.unit_mid (0 : Fin 1) t₁ l₁ l₂ t₂

private lemma wTreeRel_seq1 {d : ℕ} (t₁ t₂ t₃ : WTree (unaryOperad (MVec d)) 1)
    (l₁ l₂ : UnitInterval) :
    WTreeRel (unaryOperad (MVec d))
      (wGraft (0 : Fin 1) (wGraft (0 : Fin 1) t₁ l₁ t₂) l₂ t₃)
      (wGraft (0 : Fin 1) t₁ l₁ (wGraft (0 : Fin 1) t₂ l₂ t₃)) :=
  WTreeRel.seq_assoc (0 : Fin 1) (0 : Fin 1) t₁ l₁ t₂ l₂ t₃

private lemma wTreeRel_graftNorm {d : ℕ} (n₁ : NormTree d) (l : UnitInterval) (n₂ : NormTree d) :
    WTreeRel (unaryOperad (MVec d))
      (wGraft (0 : Fin 1) (ofNormTree n₁) l (ofNormTree n₂))
      (ofNormTree (graftNorm n₁ l n₂)) := by
  cases n₁ with
  | allZero l₁ =>
      cases n₂ with
      | allZero l₂ =>
          simp only [ofNormTree, graftNorm]
          refine WTreeRel.trans (wTreeRel_seq1 _ _ _ _ _) ?_
          refine WTreeRel.trans (wTreeRel_unit_mid1 _ _ _ _) ?_
          refine WTreeRel.trans (wTreeRel_unit_mid1 _ _ _ _) ?_
          rw [maxLen_assoc]
          exact WTreeRel.refl _
      | someChain lL c lR =>
          simp only [ofNormTree, graftNorm]
          refine WTreeRel.trans (wTreeRel_seq1 _ _ _ _ _) ?_
          refine WTreeRel.trans (wTreeRel_unit_mid1 _ _ _ _) ?_
          refine WTreeRel.trans (wTreeRel_unit_mid1 _ _ _ _) ?_
          rw [maxLen_assoc]
          exact WTreeRel.refl _
  | someChain lL c lR =>
      cases n₂ with
      | allZero l₂ =>
          simp only [ofNormTree, graftNorm]
          refine WTreeRel.trans (wTreeRel_seq1 _ _ _ _ _) ?_
          refine WTreeRel.graft_congr (0 : Fin 1) lL (WTreeRel.refl _) ?_
          refine WTreeRel.trans (wTreeRel_seq1 _ _ _ _ _) ?_
          refine WTreeRel.trans (wTreeRel_unit_mid1 _ _ _ _) ?_
          refine WTreeRel.trans (wTreeRel_unit_mid1 _ _ _ _) ?_
          rw [maxLen_assoc]
          exact WTreeRel.refl _
      | someChain lL₂ c₂ lR₂ =>
          simp only [ofNormTree, graftNorm]
          refine WTreeRel.trans (wTreeRel_seq1 _ _ _ _ _) ?_
          refine WTreeRel.graft_congr (0 : Fin 1) lL (WTreeRel.refl _) ?_
          refine WTreeRel.trans (wTreeRel_seq1 _ _ _ _ _) ?_
          refine WTreeRel.trans (wTreeRel_unit_mid1 _ _ _ _) ?_
          refine WTreeRel.trans (wTreeRel_unit_mid1 _ _ _ _) ?_
          rw [maxLen_assoc]
          refine WTreeRel.trans (WTreeRel.symm (wTreeRel_seq1 _ _ _ _ _)) ?_
          exact WTreeRel.graft_congr (0 : Fin 1) lR₂ (wTreeRel_graftRChain c _ c₂) (WTreeRel.refl _)

private lemma wTreeRel_corolla_to_norm {d : ℕ} (m : MVec d) :
    WTreeRel (unaryOperad (MVec d)) (wCorolla 1 m)
      (ofNormTree (if hm : m.val = 0 then .allZero zeroLen
        else .someChain zeroLen (.single m.val hm) zeroLen)) := by
  split_ifs with hm
  · have h1 : m = (unaryOperad (MVec d)).unit := by
      cases m; exact congrArg MVec.mk hm
    subst h1
    exact WTreeRel.symm (WTreeRel.zero_contract (0 : Fin 1)
      ((unaryOperad (MVec d)).unit) (unaryOperad (MVec d)).unit)
  · simp only [ofNormTree, ofRChain]
    have hL : WTreeRel (unaryOperad (MVec d))
        (wGraft (0 : Fin 1) (wCorolla 1 m) zeroLen (unitCorolla d)) (wCorolla 1 m) := by
      simpa [unitCorolla, unaryOperad, unaryPcomp] using
        (WTreeRel.zero_contract (P := unaryOperad (MVec d)) (m := 0) (n := 1)
          (0 : Fin 1) m (1 : MVec d))
    have hR : WTreeRel (unaryOperad (MVec d))
        (wGraft (0 : Fin 1) (unitCorolla d) zeroLen (wCorolla 1 m)) (wCorolla 1 m) := by
      simpa [unitCorolla, unaryOperad, unaryPcomp] using
        (WTreeRel.zero_contract (P := unaryOperad (MVec d)) (m := 0) (n := 1)
          (0 : Fin 1) (1 : MVec d) m)
    exact WTreeRel.symm (WTreeRel.trans (WTreeRel.graft_congr (0 : Fin 1) zeroLen
      (WTreeRel.refl _) hL) hR)

private def reduceShape {d : ℕ} : ∀ {n : ℕ} (s : TreeShape n),
    Labeling (unaryOperad (MVec d)) s → NormTree d
  | _, .corolla 1, m =>
      if hm : m.val = 0 then .allZero zeroLen
      else .someChain zeroLen (.single m.val hm) zeroLen
  | _, .corolla 0, m => PEmpty.elim m
  | _, .corolla (_ + 2), m => PEmpty.elim m
  | _, .graft _ s₁ s₂, x =>
      let ⟨x₁, l, x₂⟩ : Labeling (unaryOperad (MVec d)) s₁ × UnitInterval ×
        Labeling (unaryOperad (MVec d)) s₂ := x
      graftNorm (reduceShape s₁ x₁) l (reduceShape s₂ x₂)
  | _, .perm _ s, x => reduceShape s x

private lemma wTreeRel_reduceShape {d : ℕ} : ∀ {n : ℕ} (s : TreeShape n)
    (x : Labeling (unaryOperad (MVec d)) s) (hn : n = 1),
    WTreeRel (unaryOperad (MVec d))
      (@Eq.rec ℕ n (fun k _ => WTree (unaryOperad (MVec d)) k) ⟨s, x⟩ 1 hn)
      (ofNormTree (reduceShape s x)) := by
  intro n s
  induction s with
  | corolla k =>
      intro x hn
      cases k with
      | zero => exact PEmpty.elim x
      | succ k =>
          cases k with
          | zero => exact wTreeRel_corolla_to_norm x
          | succ k => exact PEmpty.elim x
  | graft i s₁ s₂ ih1 ih2 =>
      rename_i m n'
      intro x hn
      rcases (x : Labeling (unaryOperad (MVec d)) s₁ × UnitInterval ×
        Labeling (unaryOperad (MVec d)) s₂) with ⟨x₁, l, x₂⟩
      have h1 : m + 1 = 1 := labeling_arity_eq_one x₁
      have h2 : n' = 1 := labeling_arity_eq_one x₂
      have hm0 : m = 0 := by omega
      subst hm0; subst h2
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      subst hi
      refine WTreeRel.trans (WTreeRel.graft_congr (0 : Fin 1) l
        (ih1 x₁ rfl) (ih2 x₂ rfl)) ?_
      exact wTreeRel_graftNorm (reduceShape s₁ x₁) l (reduceShape s₂ x₂)
  | perm σ s ih =>
      intro x hn
      subst hn
      have hσ : σ = 1 := fin1_perm_eq_one σ
      subst hσ
      exact WTreeRel.trans (WTreeRel.perm_one ⟨s, x⟩) (ih x rfl)

private def reduceRaw {d : ℕ} : WRaw (unaryOperad (MVec d)) 1 → Option (RChain d)
  | Sum.inl _ => none
  | Sum.inr ⟨s, x⟩ => match reduceShape s x with
      | .allZero _ => none
      | .someChain _ c _ => some c

private def ofOptRChain {d : ℕ} : Option (RChain d) → WRaw (unaryOperad (MVec d)) 1
  | none => wRawId _
  | some c => wRawTree (ofRChain c)

private lemma wRel_reduceRaw {d : ℕ} (r : WRaw (unaryOperad (MVec d)) 1) :
    WRel (unaryOperad (MVec d)) r (ofOptRChain (reduceRaw r)) := by
  cases r with
  | inl h => exact WRel.refl _
  | inr t =>
      rcases t with ⟨s, x⟩
      have htr : WRel (unaryOperad (MVec d)) (wRawTree ⟨s, x⟩)
          (wRawTree (ofNormTree (reduceShape s x))) :=
        WRel.ofTree (wTreeRel_reduceShape s x rfl)
      simp only [reduceRaw, ofOptRChain]
      cases hred : reduceShape s x with
      | allZero l =>
          rw [hred] at htr
          exact WRel.trans htr (WRel.trans (WRel.unit_root l (unitCorolla d)) WRel.unit_alone)
      | someChain lL c lR =>
          rw [hred] at htr
          exact WRel.trans htr (WRel.trans (WRel.unit_root lL _)
            (WRel.unit_leaf (0 : Fin 1) lR (ofRChain c)))

/-- Exact evaluation of `ofRChain c`: total sum is `rChainSum c`, and interior positive
values of `(evalTree (ofRChain c)).2` are strictly above `0` and strictly below `rChainSum c`. -/
private lemma evalTree_ofRChain_fst {d : ℕ} : ∀ c : RChain d,
    (evalTree (ofRChain c)).1 = rChainSum c
  | .single m _ => rfl
  | .cons m _ l _ rest => by
      rw [ofRChain, evalTree_graft, evalTree_corolla]
      dsimp only [graftEval, rChainSum]
      rw [evalTree_ofRChain_fst rest]

private lemma evalTree_ofRChain_snd_zero {d : ℕ} : ∀ c : RChain d,
    (evalTree (ofRChain c)).2 0 = zeroLen
  | .single _ _ => rfl
  | .cons m hm l _ rest => by
      rw [ofRChain, evalTree_graft, evalTree_corolla]
      dsimp only [graftEval]
      rw [maxLen_zero_left, if_neg (Ne.symm hm)]
      have hnot : ¬ (m ≤ (0 : Fin d → ℕ)) := fun h =>
        hm (funext fun i => Nat.eq_zero_of_le_zero (h i))
      rw [if_neg hnot, maxLen_zero_left]

private lemma evalTree_ofRChain_snd_sum {d : ℕ} : ∀ c : RChain d,
    (evalTree (ofRChain c)).2 (rChainSum c) = zeroLen
  | .single _ _ => rfl
  | .cons m _ l _ rest => by
      rw [ofRChain, evalTree_graft, evalTree_corolla]
      dsimp only [graftEval, rChainSum]
      rw [maxLen_zero_left]
      have hne : m + rChainSum rest ≠ m := by
        intro h
        apply rChainSum_ne_zero rest
        funext i
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
        omega
      have hle : m ≤ m + rChainSum rest := fun i => Nat.le_add_right _ _
      have hsub : m + rChainSum rest - m = rChainSum rest := by
        funext i; simp only [Pi.sub_apply, Pi.add_apply]; omega
      rw [if_neg hne, maxLen_zero_left, if_pos hle, hsub]
      exact evalTree_ofRChain_snd_sum rest

private lemma evalRaw_ofRChain {d : ℕ} (c : RChain d) :
    evalRaw (wRawTree (ofRChain c)) = evalTree (ofRChain c) := by
  refine Prod.ext rfl (funext fun q => ?_)
  change (if q = 0 ∨ q = (evalTree (ofRChain c)).1 then zeroLen else (evalTree (ofRChain c)).2 q) =
    (evalTree (ofRChain c)).2 q
  split_ifs with hq
  · rcases hq with rfl | rfl
    · exact (evalTree_ofRChain_snd_zero c).symm
    · rw [evalTree_ofRChain_fst]; exact (evalTree_ofRChain_snd_sum c).symm
  · rfl

private lemma evalTree_ofRChain_cons_lt {d : ℕ} (m : Fin d → ℕ) (hm : m ≠ 0)
    (l : UnitInterval) (hl : 0 < l.1) (rest : RChain d) (q : Fin d → ℕ)
    (hpos : 0 < ((evalTree (ofRChain (.cons m hm l hl rest))).2 q).1) :
    m ≤ q := by
  rw [ofRChain, evalTree_graft, evalTree_corolla] at hpos
  dsimp only [graftEval] at hpos
  rw [maxLen_zero_left] at hpos
  by_contra hnot
  have hne : q ≠ m := fun he => hnot (he ▸ le_rfl)
  rw [if_neg hne, if_neg hnot, maxLen_zero_left] at hpos
  exact lt_irrefl 0 hpos

private lemma evalRaw_ofOptRChain_inj {d : ℕ} {o₁ o₂ : Option (RChain d)}
    (h : evalRaw (ofOptRChain o₁) = evalRaw (ofOptRChain o₂)) : o₁ = o₂ := by
  cases o₁ with
  | none =>
      cases o₂ with
      | none => rfl
      | some c₂ =>
          have h1 := congrArg Prod.fst h
          rw [ofOptRChain, ofOptRChain, evalRaw_ofRChain, evalTree_ofRChain_fst] at h1
          exact (rChainSum_ne_zero c₂ h1.symm).elim
  | some c₁ =>
      cases o₂ with
      | none =>
          have h1 := congrArg Prod.fst h
          rw [ofOptRChain, ofOptRChain, evalRaw_ofRChain, evalTree_ofRChain_fst] at h1
          exact (rChainSum_ne_zero c₁ h1).elim
      | some c₂ =>
          rw [ofOptRChain, ofOptRChain, evalRaw_ofRChain, evalRaw_ofRChain] at h
          congr 1
          revert c₂
          induction c₁ with
          | single m₁ hm₁ =>
              intro c₂ h
              cases c₂ with
              | single m₂ hm₂ =>
                  have hm : m₁ = m₂ := congrArg Prod.fst h
                  subst hm; rfl
              | cons m₂ hm₂ l₂ hl₂ r₂ =>
                  have hv := congrFun (congrArg Prod.snd h) m₂
                  rw [ofRChain, ofRChain, evalTree_corolla, evalTree_graft, evalTree_corolla] at hv
                  dsimp only [graftEval] at hv
                  rw [maxLen_zero_left, if_pos rfl, if_pos le_rfl] at hv
                  have hlz : l₂.1 ≤ 0 := by
                    have hle : l₂.1 ≤ (maxLen l₂ ((evalTree (ofRChain r₂)).2 (m₂ - m₂))).1 :=
                      le_max_left _ _
                    rw [← hv] at hle
                    exact hle
                  linarith
          | cons m₁ hm₁ l₁ hl₁ r₁ ih =>
              intro c₂ h
              cases c₂ with
              | single m₂ hm₂ =>
                  have hv := congrFun (congrArg Prod.snd h) m₁
                  rw [ofRChain, ofRChain, evalTree_graft, evalTree_corolla, evalTree_corolla] at hv
                  dsimp only [graftEval] at hv
                  rw [maxLen_zero_left, if_pos rfl, if_pos le_rfl] at hv
                  have hlz : l₁.1 ≤ 0 := by
                    have hle : l₁.1 ≤ (maxLen l₁ ((evalTree (ofRChain r₁)).2 (m₁ - m₁))).1 :=
                      le_max_left _ _
                    rw [hv] at hle
                    exact hle
                  linarith
              | cons m₂ hm₂ l₂ hl₂ r₂ =>
                  have hpos1 : 0 < ((evalTree (ofRChain (.cons m₁ hm₁ l₁ hl₁ r₁))).2 m₁).1 := by
                    rw [ofRChain, evalTree_graft, evalTree_corolla]
                    dsimp only [graftEval]
                    rw [maxLen_zero_left, if_pos rfl]
                    exact lt_of_lt_of_le hl₁ (le_max_left _ _)
                  have hpos2 : 0 < ((evalTree (ofRChain (.cons m₂ hm₂ l₂ hl₂ r₂))).2 m₂).1 := by
                    rw [ofRChain, evalTree_graft, evalTree_corolla]
                    dsimp only [graftEval]
                    rw [maxLen_zero_left, if_pos rfl]
                    exact lt_of_lt_of_le hl₂ (le_max_left _ _)
                  have hle12 : m₂ ≤ m₁ := evalTree_ofRChain_cons_lt m₂ hm₂ l₂ hl₂ r₂ m₁
                    (by rw [← h]; exact hpos1)
                  have hle21 : m₁ ≤ m₂ := evalTree_ofRChain_cons_lt m₁ hm₁ l₁ hl₁ r₁ m₂
                    (by rw [h]; exact hpos2)
                  have hm : m₁ = m₂ := le_antisymm hle21 hle12
                  subst hm
                  have hv := congrFun (congrArg Prod.snd h) m₁
                  rw [ofRChain, ofRChain, evalTree_graft, evalTree_corolla,
                    evalTree_graft, evalTree_corolla] at hv
                  dsimp only [graftEval] at hv
                  rw [maxLen_zero_left, maxLen_zero_left, if_pos rfl, if_pos rfl,
                    if_pos le_rfl, if_pos le_rfl] at hv
                  have hsub0 : m₁ - m₁ = 0 := funext fun i => Nat.sub_self _
                  rw [hsub0, evalTree_ofRChain_snd_zero, evalTree_ofRChain_snd_zero,
                    maxLen_zero_right, maxLen_zero_right] at hv
                  subst hv
                  have hsum : rChainSum r₁ = rChainSum r₂ := by
                    have hs := congrArg Prod.fst h
                    rw [evalTree_ofRChain_fst, evalTree_ofRChain_fst] at hs
                    simp only [rChainSum] at hs
                    funext i
                    have hi := congrFun hs i
                    simp only [Pi.add_apply] at hi
                    omega
                  have hr : evalTree (ofRChain r₁) = evalTree (ofRChain r₂) := by
                    refine Prod.ext (by rw [evalTree_ofRChain_fst, evalTree_ofRChain_fst, hsum]) ?_
                    funext q
                    by_cases hq0 : q = 0
                    · subst hq0; rw [evalTree_ofRChain_snd_zero, evalTree_ofRChain_snd_zero]
                    · have hvq := congrFun (congrArg Prod.snd h) (m₁ + q)
                      have hne : m₁ + q ≠ m₁ := by
                        intro he; apply hq0; funext i
                        have hi := congrFun he i
                        simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; omega
                      have hle : m₁ ≤ m₁ + q := fun i => Nat.le_add_right _ _
                      have hsub : m₁ + q - m₁ = q := by
                        funext i; simp only [Pi.sub_apply, Pi.add_apply]; omega
                      rw [ofRChain, ofRChain, evalTree_graft, evalTree_corolla,
                        evalTree_graft, evalTree_corolla] at hvq
                      dsimp only [graftEval] at hvq
                      rw [maxLen_zero_left, maxLen_zero_left, if_neg hne,
                        maxLen_zero_left, maxLen_zero_left, if_pos hle, if_pos hle, hsub] at hvq
                      exact hvq
                  have hrr := ih r₂ hr
                  subst hrr; rfl

private lemma evalRaw_eq_iff_wRel {d n : ℕ} (r₁ r₂ : WRaw (unaryOperad (MVec d)) n) :
    evalRaw r₁ = evalRaw r₂ ↔ WRel (unaryOperad (MVec d)) r₁ r₂ := by
  constructor
  · intro h
    have hn : n = 1 := wRaw_arity_eq_one r₁
    subst hn
    have h1 := wRel_reduceRaw r₁
    have h2 := wRel_reduceRaw r₂
    have heq : evalRaw (ofOptRChain (reduceRaw r₁)) = evalRaw (ofOptRChain (reduceRaw r₂)) := by
      rw [← evalRaw_wRel h1, ← evalRaw_wRel h2, h]
    have hred := evalRaw_ofOptRChain_inj heq
    rw [hred] at h1
    exact WRel.trans h1 (WRel.symm h2)
  · exact evalRaw_wRel

/-! ### Part 5: Topology, monoid structure, and `IsWConstruction` for `WMon d` -/

/-- The model monoid `W(unaryOperad (MVec d))(1)` as a subspace of
`(Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval)` with discrete topology on `Fin d → ℕ`. -/
private def WMon (d : ℕ) : Type :=
  { z : (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval) //
      ∃ r : WRaw (unaryOperad (MVec d)) 1, evalRaw r = z }

private instance (d : ℕ) : TopologicalSpace (WMon d) :=
  @instTopologicalSpaceSubtype _ _
    (@instTopologicalSpaceProd _ _ ⊥ inferInstance)

private instance (d : ℕ) : T2Space (WMon d) := by
  let : TopologicalSpace (Fin d → ℕ) := ⊥
  let : DiscreteTopology (Fin d → ℕ) := ⟨rfl⟩
  change T2Space { z : (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval) //
      ∃ r : WRaw (unaryOperad (MVec d)) 1, evalRaw r = z }
  exact inferInstance

private def wMonMk {d : ℕ} (r : WRaw (unaryOperad (MVec d)) 1) : WMon d :=
  ⟨evalRaw r, ⟨r, rfl⟩⟩

private def wMonMulRaw {d : ℕ}
    (z₁ z₂ : (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval)) :
    (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval) :=
  if z₁.1 = 0 then z₂
  else if z₂.1 = 0 then z₁
  else
    (z₁.1 + z₂.1, fun q =>
      if q = 0 ∨ q = z₁.1 + z₂.1 then zeroLen
      else maxLen (z₁.2 q)
        (maxLen (if q = z₁.1 then oneLen else zeroLen)
          (if z₁.1 ≤ q then z₂.2 (q - z₁.1) else zeroLen)))

private lemma evalRaw_pcomp {d : ℕ} (r₁ r₂ : WRaw (unaryOperad (MVec d)) 1) :
    evalRaw (wRawPcomp (0 : Fin 1) r₁ r₂) = wMonMulRaw (evalRaw r₁) (evalRaw r₂) := by
  cases r₁ with
  | inl h =>
      change evalRaw r₂ = wMonMulRaw (0, fun _ => zeroLen) (evalRaw r₂)
      simp [wMonMulRaw]
  | inr t₁ =>
      cases r₂ with
      | inl h =>
          change evalRaw (Sum.inr t₁) = wMonMulRaw (evalRaw (Sum.inr t₁)) (0, fun _ => zeroLen)
          simp only [wMonMulRaw]
          split_ifs with h1
          · change (evalTree t₁).1 = 0 at h1
            simp only [evalRaw]
            refine Prod.ext h1 (funext fun q => ?_)
            dsimp only
            by_cases hq : q = 0
            · simp [hq]
            · rw [if_neg (by simp [hq, h1])]
              have hnot : ¬ (q ≤ (evalTree t₁).1) := by
                rw [h1]; exact fun hle => hq (funext fun i => Nat.eq_zero_of_le_zero (hle i))
              exact evalShape_support t₁.1 t₁.2 q hnot
          · rfl
      | inr t₂ =>
          change evalRaw (Sum.inr (wGraft (0 : Fin 1) t₁ oneLen t₂)) =
            wMonMulRaw (evalRaw (Sum.inr t₁)) (evalRaw (Sum.inr t₂))
          set p₁ := (evalTree t₁).1
          set f₁ := (evalTree t₁).2
          set p₂ := (evalTree t₂).1
          set f₂ := (evalTree t₂).2
          simp only [wMonMulRaw, evalRaw, evalTree, wGraft, evalShape]
          change (p₁ + p₂, fun q => if q = 0 ∨ q = p₁ + p₂ then zeroLen else
              maxLen (f₁ q) (maxLen (if q = p₁ then oneLen else zeroLen)
                (if p₁ ≤ q then f₂ (q - p₁) else zeroLen))) =
            if p₁ = 0 then (p₂, fun q => if q = 0 ∨ q = p₂ then zeroLen else f₂ q)
            else if p₂ = 0 then (p₁, fun q => if q = 0 ∨ q = p₁ then zeroLen else f₁ q)
            else (p₁ + p₂, fun q => if q = 0 ∨ q = p₁ + p₂ then zeroLen else
              maxLen (if q = 0 ∨ q = p₁ then zeroLen else f₁ q)
                (maxLen (if q = p₁ then oneLen else zeroLen)
                  (if p₁ ≤ q then (if q - p₁ = 0 ∨ q - p₁ = p₂ then zeroLen else f₂ (q - p₁))
                    else zeroLen)))
          split_ifs with hp1 hp2
          · refine Prod.ext (by rw [hp1, zero_add]) (funext fun q => ?_)
            dsimp only
            rw [hp1, zero_add]
            by_cases hq : q = 0 ∨ q = p₂
            · rw [if_pos hq, if_pos hq]
            · rw [if_neg hq, if_neg hq]
              have hq0 : q ≠ 0 := fun h => hq (Or.inl h)
              have hnot : ¬ (q ≤ (evalShape t₁.1 t₁.2).1) := by
                change ¬ (q ≤ p₁); rw [hp1]
                exact fun hle => hq0 (funext fun i => Nat.eq_zero_of_le_zero (hle i))
              have hf1 : f₁ q = zeroLen := evalShape_support t₁.1 t₁.2 q hnot
              have h0le : (0 : Fin d → ℕ) ≤ q := fun _ => Nat.zero_le _
              have hsub0 : q - 0 = q := funext fun i => Nat.sub_zero _
              rw [hf1, if_neg hq0, if_pos h0le, hsub0, maxLen_zero_left, maxLen_zero_left]
          · refine Prod.ext (by rw [hp2, add_zero]) (funext fun q => ?_)
            dsimp only
            rw [hp2, add_zero]
            by_cases hq : q = 0 ∨ q = p₁
            · rw [if_pos hq, if_pos hq]
            · rw [if_neg hq, if_neg hq]
              have hqp1 : q ≠ p₁ := fun h => hq (Or.inr h)
              rw [if_neg hqp1, maxLen_zero_left]
              by_cases hle : p₁ ≤ q
              · rw [if_pos hle]
                have hsubne : q - p₁ ≠ 0 := fun h => hqp1 (vec_le_sub_eq_zero.mp ⟨hle, h⟩)
                have hnot : ¬ (q - p₁ ≤ (evalShape t₂.1 t₂.2).1) := by
                  change ¬ (q - p₁ ≤ p₂); rw [hp2]
                  exact fun h => hsubne (funext fun i => Nat.eq_zero_of_le_zero (h i))
                have hf2 : f₂ (q - p₁) = zeroLen := evalShape_support t₂.1 t₂.2 (q - p₁) hnot
                rw [hf2, maxLen_zero_right]
              · rw [if_neg hle, maxLen_zero_right]
          · refine Prod.ext rfl (funext fun q => ?_)
            dsimp only
            by_cases hq : q = 0 ∨ q = p₁ + p₂
            · rw [if_pos hq, if_pos hq]
            · rw [if_neg hq, if_neg hq]
              have hq0 : q ≠ 0 := fun h => hq (Or.inl h)
              have hq12 : q ≠ p₁ + p₂ := fun h => hq (Or.inr h)
              by_cases hqp1 : q = p₁
              · subst hqp1
                simp [maxLen_one_left, maxLen_one_right]
              · have hq01 : ¬ (q = 0 ∨ q = p₁) := fun h => h.elim hq0 hqp1
                rw [if_neg hq01, if_neg hqp1, maxLen_zero_left, maxLen_zero_left]
                by_cases hle : p₁ ≤ q
                · rw [if_pos hle, if_pos hle]
                  have hs0 : q - p₁ ≠ 0 := fun h => hqp1 (vec_le_sub_eq_zero.mp ⟨hle, h⟩)
                  have hs2 : q - p₁ ≠ p₂ := fun h => hq12 (vec_le_sub_eq.mp ⟨hle, h⟩)
                  have hs02 : ¬ (q - p₁ = 0 ∨ q - p₁ = p₂) := fun h => h.elim hs0 hs2
                  rw [if_neg hs02]
                · rw [if_neg hle, if_neg hle]

private instance (d : ℕ) : Monoid (WMon d) where
  one := wMonMk (wRawId _)
  mul x y := ⟨wMonMulRaw x.1 y.1, by
    rcases x.2 with ⟨r₁, hr₁⟩; rcases y.2 with ⟨r₂, hr₂⟩
    exact ⟨wRawPcomp (0 : Fin 1) r₁ r₂, by rw [evalRaw_pcomp, hr₁, hr₂]⟩⟩
  mul_assoc x y z := by
    rcases x with ⟨_, ⟨r₁, rfl⟩⟩
    rcases y with ⟨_, ⟨r₂, rfl⟩⟩
    rcases z with ⟨_, ⟨r₃, rfl⟩⟩
    apply Subtype.ext
    change wMonMulRaw (wMonMulRaw (evalRaw r₁) (evalRaw r₂)) (evalRaw r₃) =
      wMonMulRaw (evalRaw r₁) (wMonMulRaw (evalRaw r₂) (evalRaw r₃))
    rw [← evalRaw_pcomp, ← evalRaw_pcomp, ← evalRaw_pcomp, ← evalRaw_pcomp]
    cases r₁ with
    | inl h => rfl
    | inr t₁ =>
        cases r₂ with
        | inl h => rfl
        | inr t₂ =>
            cases r₃ with
            | inl h => rfl
            | inr t₃ =>
                exact evalRaw_wRel (WRel.ofTree (wTreeRel_seq1 t₁ t₂ t₃ oneLen oneLen))
  one_mul x := by
    rcases x with ⟨_, ⟨r, rfl⟩⟩
    apply Subtype.ext
    change wMonMulRaw (0, fun _ => zeroLen) (evalRaw r) = evalRaw r
    simp [wMonMulRaw]
  mul_one x := by
    rcases x with ⟨_, ⟨r, rfl⟩⟩
    apply Subtype.ext
    change wMonMulRaw (evalRaw r) (evalRaw (wRawId (unaryOperad (MVec d)))) = evalRaw r
    rw [← evalRaw_pcomp]
    cases r <;> rfl

/-- Helper: a function depending on a discrete parameter `g x : ι` and continuously on `x`
for each fixed parameter value is continuous. -/
private lemma continuous_of_discrete_param {α β ι : Type}
    [TopologicalSpace α] [TopologicalSpace β]
    (g : α → ι) (hg : @Continuous α ι _ ⊥ g)
    (F : ι → α → β) (hF : ∀ i, Continuous (F i)) :
    Continuous (fun x => F (g x) x) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hopen : IsOpen (g ⁻¹' {g x}) :=
    (@continuous_def α ι _ ⊥ g).mp hg {g x} trivial
  have hmem : g ⁻¹' {g x} ∈ nhds x := hopen.mem_nhds rfl
  refine (hF (g x)).continuousAt.congr ?_
  filter_upwards [hmem] with y hy
  have : g y = g x := hy
  rw [this]

private instance (d : ℕ) : ContinuousMul (WMon d) where
  continuous_mul := by
    let : TopologicalSpace (Fin d → ℕ) := ⊥
    let : DiscreteTopology (Fin d → ℕ) := ⟨rfl⟩
    let T := (Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval)
    have hcont : Continuous (fun p : T × T => wMonMulRaw p.1 p.2) := by
      refine continuous_of_discrete_param
        (g := fun p : T × T => (p.1.1, p.2.1))
        (by
          have h1 : Continuous (fun p : T × T => p.1.1) := continuous_fst.comp continuous_fst
          have h2 : Continuous (fun p : T × T => p.2.1) := continuous_fst.comp continuous_snd
          have hprod : Continuous (fun p : T × T => (p.1.1, p.2.1)) := h1.prodMk h2
          rwa [show (@instTopologicalSpaceProd (Fin d → ℕ) (Fin d → ℕ) ⊥ ⊥) = ⊥ from
            DiscreteTopology.eq_bot] at hprod)
        (F := fun (q0 : (Fin d → ℕ) × (Fin d → ℕ)) (p : T × T) =>
          if q0.1 = 0 then p.2
          else if q0.2 = 0 then p.1
          else (q0.1 + q0.2, fun q =>
            if q = 0 ∨ q = q0.1 + q0.2 then zeroLen
            else maxLen (p.1.2 q)
              (maxLen (if q = q0.1 then oneLen else zeroLen)
                (if q0.1 ≤ q then p.2.2 (q - q0.1) else zeroLen))))
        ?_
      rintro ⟨p₁, p₂⟩
      dsimp only
      split_ifs
      · exact continuous_snd
      · exact continuous_fst
      · refine continuous_const.prodMk (continuous_pi fun q => ?_)
        by_cases hq : q = 0 ∨ q = p₁ + p₂
        · simp only [if_pos hq]
          exact continuous_const
        · simp only [if_neg hq]
          have hc1 : Continuous (fun p : T × T => p.1.2 q) :=
            (continuous_apply q).comp (continuous_snd.comp continuous_fst)
          have hc2 : Continuous (fun p : T × T =>
              if p₁ ≤ q then p.2.2 (q - p₁) else zeroLen) := by
            split_ifs
            · exact (continuous_apply (q - p₁)).comp (continuous_snd.comp continuous_snd)
            · exact continuous_const
          exact continuous_maxLen.comp (hc1.prodMk (continuous_maxLen.comp
            (continuous_const.prodMk hc2)))
    refine Continuous.subtype_mk ?_ _
    exact hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

private lemma continuous_evalShape {d : ℕ} : ∀ {n : ℕ} (s : TreeShape n),
    @Continuous (Labeling (unaryOperad (MVec d)) s)
      ((Fin d → ℕ) × ((Fin d → ℕ) → UnitInterval))
      (labelingTop (unaryOperad (MVec d)) s)
      (@instTopologicalSpaceProd _ _ ⊥ inferInstance)
      (evalShape s)
  | _, .corolla 1 => by
      let : TopologicalSpace (Fin d → ℕ) := ⊥
      change Continuous (fun m : MVec d => (m.val, fun _ => zeroLen))
      exact continuous_of_discreteTopology
  | _, .corolla 0 => by
      let : TopologicalSpace (Fin d → ℕ) := ⊥
      exact continuous_of_empty PEmpty.elim _
  | _, .corolla (_ + 2) => by
      let : TopologicalSpace (Fin d → ℕ) := ⊥
      exact continuous_of_empty PEmpty.elim _
  | _, .graft _ s₁ s₂ => by
      let : TopologicalSpace (Labeling (unaryOperad (MVec d)) s₁) :=
        labelingTop (unaryOperad (MVec d)) s₁
      let : TopologicalSpace (Labeling (unaryOperad (MVec d)) s₂) :=
        labelingTop (unaryOperad (MVec d)) s₂
      let : TopologicalSpace (Fin d → ℕ) := ⊥
      let : DiscreteTopology (Fin d → ℕ) := ⟨rfl⟩
      have ih1 := continuous_evalShape (d := d) s₁
      have ih2 := continuous_evalShape (d := d) s₂
      let L := Labeling (unaryOperad (MVec d)) s₁ × UnitInterval ×
        Labeling (unaryOperad (MVec d)) s₂
      have hp1 : Continuous (fun x : L => (evalShape s₁ x.1).1) :=
        continuous_fst.comp (ih1.comp continuous_fst)
      have hp2 : Continuous (fun x : L => (evalShape s₂ x.2.2).1) :=
        continuous_fst.comp (ih2.comp (continuous_snd.comp continuous_snd))
      have hfst : Continuous (fun x : L => (evalShape s₁ x.1).1 + (evalShape s₂ x.2.2).1) := by
        have hp := hp1.prodMk hp2
        have hadd : Continuous (fun p : (Fin d → ℕ) × (Fin d → ℕ) => p.1 + p.2) :=
          continuous_of_discreteTopology
        exact hadd.comp hp
      change Continuous (fun x : L => ((evalShape s₁ x.1).1 + (evalShape s₂ x.2.2).1,
        fun q => maxLen ((evalShape s₁ x.1).2 q)
          (maxLen (if q = (evalShape s₁ x.1).1 then x.2.1 else zeroLen)
            (if (evalShape s₁ x.1).1 ≤ q then (evalShape s₂ x.2.2).2 (q - (evalShape s₁ x.1).1)
              else zeroLen))))
      refine hfst.prodMk (continuous_pi fun q => ?_)
      refine continuous_of_discrete_param (g := fun x : L => (evalShape s₁ x.1).1) hp1
        (F := fun p₁ (x : L) =>
          maxLen ((evalShape s₁ x.1).2 q)
            (maxLen (if q = p₁ then x.2.1 else zeroLen)
              (if p₁ ≤ q then (evalShape s₂ x.2.2).2 (q - p₁) else zeroLen))) ?_
      intro p₁
      have hc1 : Continuous (fun x : L => (evalShape s₁ x.1).2 q) :=
        (continuous_apply q).comp (continuous_snd.comp (ih1.comp continuous_fst))
      have hc2 : Continuous (fun x : L => if q = p₁ then x.2.1 else zeroLen) := by
        split_ifs
        · exact continuous_fst.comp continuous_snd
        · exact continuous_const
      have hc3 : Continuous (fun x : L =>
            if p₁ ≤ q then (evalShape s₂ x.2.2).2 (q - p₁) else zeroLen) := by
        split_ifs
        · exact (continuous_apply (q - p₁)).comp
            (continuous_snd.comp (ih2.comp (continuous_snd.comp continuous_snd)))
        · exact continuous_const
      exact continuous_maxLen.comp (hc1.prodMk (continuous_maxLen.comp (hc2.prodMk hc3)))
  | _, .perm _ s => continuous_evalShape (d := d) s

private lemma continuous_wMonMk (d : ℕ) :
    @Continuous (WRaw (unaryOperad (MVec d)) 1) (WMon d)
      (wRawTop (unaryOperad (MVec d)) 1) inferInstance wMonMk := by
  let : TopologicalSpace (PLift (1 = 1)) := ⊥
  let : TopologicalSpace (WTree (unaryOperad (MVec d)) 1) := wTreeTop (unaryOperad (MVec d)) 1
  let : TopologicalSpace (Fin d → ℕ) := ⊥
  refine Continuous.subtype_mk ?_ _
  refine continuous_sum_dom.mpr ⟨continuous_const, ?_⟩
  refine continuous_sigma_iff.mpr fun s => ?_
  let := labelingTop (unaryOperad (MVec d)) s
  have hs := continuous_evalShape (d := d) s
  refine (continuous_fst.comp hs).prodMk (continuous_pi fun q => ?_)
  refine continuous_of_discrete_param (g := fun x => (evalShape s x).1)
    (continuous_fst.comp hs)
    (F := fun p x => if q = 0 ∨ q = p then zeroLen else (evalShape s x).2 q) ?_
  intro p
  split_ifs
  · exact continuous_const
  · exact (continuous_apply q).comp (continuous_snd.comp hs)

/-- Finite set of reduced vertex-label lists with nonzero entries summing to `p`. -/
private def RShape {d : ℕ} (p : Fin d → ℕ) : Type :=
  { L : List (Fin d → ℕ) // (∀ m ∈ L, m ≠ 0) ∧ L.sum = p }

private lemma rShape_finite {d : ℕ} (p : Fin d → ℕ) : Finite (RShape p) := by
  let S : Finset (Fin d → ℕ) := Fintype.piFinset fun i => Finset.Iic (p i)
  let N : ℕ := ∑ i : Fin d, p i
  have hmem : ∀ (L : List (Fin d → ℕ)), L.sum = p → ∀ m ∈ L, m ∈ S := by
    intro L hL m hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Iic, ← hL]
    have hle : m ≤ L.sum := List.single_le_sum (fun x _ => fun _ => Nat.zero_le _) m hm
    exact hle i
  have hlen : ∀ (L : List (Fin d → ℕ)), (∀ m ∈ L, m ≠ 0) → L.sum = p → L.length ≤ N := by
    intro L hnz hL
    have hsum_ge : L.length ≤ ∑ i : Fin d, L.sum i := by
      clear hL
      induction L with
      | nil => simp
      | cons a tl ih =>
          have ha : a ≠ 0 := hnz a List.mem_cons_self
          have hex : ∃ i, 0 < a i := by
            by_contra h
            push Not at h
            exact ha (funext fun i => Nat.eq_zero_of_le_zero (h i))
          rcases hex with ⟨i₀, hi₀⟩
          have h1 : 1 ≤ ∑ i : Fin d, a i :=
            le_trans hi₀ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
          have h2 : tl.length ≤ ∑ i : Fin d, tl.sum i :=
            ih (fun m hm => hnz m (List.mem_cons_of_mem _ hm))
          simp only [List.length_cons, List.sum_cons, Pi.add_apply, Finset.sum_add_distrib]
          omega
    rw [hL] at hsum_ge
    exact hsum_ge
  let f : RShape p → Σ k : Fin (N + 1), Fin k.1 → S := fun ⟨L, hnz, hL⟩ =>
    ⟨⟨L.length, Nat.lt_succ_of_le (hlen L hnz hL)⟩,
      fun i => ⟨L.get i, hmem L hL (L.get i) (List.get_mem L i)⟩⟩
  refine Finite.of_injective f ?_
  rintro ⟨L₁, _, _⟩ ⟨L₂, _, _⟩ heq
  apply Subtype.ext
  have hlen_eq : L₁.length = L₂.length := congrArg (fun z => z.1.1) heq
  refine List.ext_get hlen_eq fun i hi1 hi2 => ?_
  have hfn : ∀ (k₁ k₂ : Fin (N + 1)) (g₁ : Fin k₁.1 → S) (g₂ : Fin k₂.1 → S),
      (⟨k₁, g₁⟩ : Σ k : Fin (N + 1), Fin k.1 → S) = ⟨k₂, g₂⟩ →
      ∀ (i : ℕ) (h1 : i < k₁.1) (h2 : i < k₂.1), (g₁ ⟨i, h1⟩).1 = (g₂ ⟨i, h2⟩).1 := by
    intro k₁ k₂ g₁ g₂ h i h1 h2
    cases h
    rfl
  exact hfn _ _ _ _ heq i hi1 hi2

/-- Right-nested unary tree shape of `k + 1` vertices. -/
private def rightChainShape : ℕ → TreeShape 1
  | 0 => .corolla 1
  | k + 1 => .graft (0 : Fin 1) (.corolla 1) (rightChainShape k)

private def rightChainLabel {d : ℕ} : ∀ (L : List (Fin d → ℕ)), L ≠ [] →
    (Fin (L.length - 1) → UnitInterval) →
      Labeling (unaryOperad (MVec d)) (rightChainShape (L.length - 1))
  | [m], _, _ => (⟨m⟩ : MVec d)
  | m :: m' :: tl, _, v =>
      ((⟨m⟩ : MVec d), v ⟨0, Nat.zero_lt_succ _⟩,
        rightChainLabel (m' :: tl) (List.cons_ne_nil _ _)
          (fun i => v ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
  | [], hL, _ => (hL rfl).elim

private def rightChainTree {d : ℕ} (L : List (Fin d → ℕ)) (hL : L ≠ [])
    (v : Fin (L.length - 1) → UnitInterval) : WTree (unaryOperad (MVec d)) 1 :=
  ⟨rightChainShape (L.length - 1), rightChainLabel L hL v⟩

private lemma rightChain_cons {d : ℕ} (m m' : Fin d → ℕ) (tl : List (Fin d → ℕ))
    (v : Fin ((m :: m' :: tl).length - 1) → UnitInterval) :
    rightChainTree (m :: m' :: tl) (List.cons_ne_nil _ _) v =
    wGraft (0 : Fin 1) (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩)
      (v ⟨0, Nat.zero_lt_succ _⟩)
      (rightChainTree (m' :: tl) (List.cons_ne_nil _ _)
        (fun i => v ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := rfl

private lemma continuous_rightChainLabel {d : ℕ} : ∀ (L : List (Fin d → ℕ)) (hL : L ≠ []),
    @Continuous (Fin (L.length - 1) → UnitInterval)
      (Labeling (unaryOperad (MVec d)) (rightChainShape (L.length - 1)))
      inferInstance (labelingTop (unaryOperad (MVec d)) (rightChainShape (L.length - 1)))
      (rightChainLabel L hL)
  | [m], _ => continuous_const
  | m :: m' :: tl, _ => by
      let := labelingTop (unaryOperad (MVec d)) (rightChainShape ((m' :: tl).length - 1))
      refine continuous_const.prodMk
        ((continuous_apply (⟨0, Nat.zero_lt_succ _⟩ : Fin ((m :: m' :: tl).length - 1))).prodMk ?_)
      have ih := continuous_rightChainLabel (d := d) (m' :: tl) (List.cons_ne_nil _ _)
      exact ih.comp (continuous_pi fun i => continuous_apply _)
  | [], hL => (hL rfl).elim

private def rChainToShape {d : ℕ} : RChain d → List (Fin d → ℕ)
  | .single m _ => [m]
  | .cons m _ _ _ rest => m :: rChainToShape rest

private lemma rChainToShape_props {d : ℕ} : ∀ c : RChain d,
    (∀ m ∈ rChainToShape c, m ≠ 0) ∧ (rChainToShape c).sum = rChainSum c ∧ rChainToShape c ≠ []
  | .single m hm => ⟨by simp [rChainToShape, hm], by simp [rChainToShape, rChainSum],
      List.cons_ne_nil _ _⟩
  | .cons m hm _ _ rest => by
      rcases rChainToShape_props rest with ⟨h1, h2, _⟩
      refine ⟨?_, ?_, List.cons_ne_nil _ _⟩
      · intro x hx
        simp only [rChainToShape, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hm
        · exact h1 x hx
      · simp [rChainToShape, rChainSum, h2]

private def rChainEdges {d : ℕ} : ∀ c : RChain d, Fin ((rChainToShape c).length - 1) → UnitInterval
  | .single _ _, i => Fin.elim0 i
  | .cons _ _ l _ rest, i =>
      if hi : i.1 = 0 then l
      else rChainEdges rest ⟨i.1 - 1, by
        rcases rChainToShape_props rest with ⟨_, _, hne⟩
        have hpos : 0 < (rChainToShape rest).length := List.length_pos_iff.mpr hne
        have hi2 : i.1 < (rChainToShape rest).length := by
          simpa [rChainToShape] using i.2
        omega⟩

private lemma rightChain_eq_ofRChain {d : ℕ} : ∀ c : RChain d,
    rightChainTree (rChainToShape c) (rChainToShape_props c).2.2 (rChainEdges c) = ofRChain c
  | .single _ _ => rfl
  | .cons m hm l hl rest => by
      have ih := rightChain_eq_ofRChain rest
      cases rest with
      | single m' hm' =>
          rfl
      | cons m' hm' l' hl' r' =>
          let v : Fin ((m :: m' :: rChainToShape r').length - 1) → UnitInterval :=
            rChainEdges (.cons m hm l hl (.cons m' hm' l' hl' r'))
          change rightChainTree (m :: m' :: rChainToShape r') (List.cons_ne_nil _ _) v = _
          rw [rightChain_cons]
          have h0 : v ⟨0, Nat.zero_lt_succ _⟩ = l := rfl
          have hs : (fun i : Fin ((m' :: rChainToShape r').length - 1) =>
              v ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) =
              rChainEdges (.cons m' hm' l' hl' r') := by
            funext i; simp [v, rChainEdges]
          rw [h0, hs]
          exact congrArg (wGraft (0 : Fin 1) (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩) l) ih

private lemma isQuotientMap_wMonMk (d : ℕ) :
    @Topology.IsQuotientMap (WRaw (unaryOperad (MVec d)) 1) (WMon d)
      (wRawTop (unaryOperad (MVec d)) 1) inferInstance wMonMk := by
  let : TopologicalSpace (PLift (1 = 1)) := ⊥
  let : TopologicalSpace (WTree (unaryOperad (MVec d)) 1) := wTreeTop (unaryOperad (MVec d)) 1
  let : TopologicalSpace (Fin d → ℕ) := ⊥
  have hiff : ∀ U : Set (WMon d), IsOpen U ↔ IsOpen (wMonMk ⁻¹' U) := by
    intro U
    refine ⟨fun hU => hU.preimage (continuous_wMonMk d), fun hpre => ?_⟩
    -- Show U is open in WMon d by checking each discrete fiber {z : WMon d | z.1.1 = p}!
    rw [isOpen_iff_forall_mem_open]
    intro z hzU
    set p := z.1.1
    let Kp : Type := Σ L : RShape p, Fin (L.1.length - 1) → UnitInterval
    let : Finite (RShape p) := rShape_finite p
    let : Fintype (RShape p) := Fintype.ofFinite (RShape p)
    let : TopologicalSpace (RShape p) := ⊥
    let : CompactSpace Kp := inferInstance
    let emb : Kp → WRaw (unaryOperad (MVec d)) 1 := fun ⟨L, v⟩ =>
      if hL : L.1 = [] then wRawId _
      else wRawTree (rightChainTree L.1 hL v)
    have hemb : Continuous emb := by
      refine continuous_sigma_iff.mpr fun L => ?_
      change Continuous (fun v => if hL : L.1 = [] then wRawId _
        else wRawTree (rightChainTree L.1 hL v))
      split_ifs with hL
      · exact continuous_const
      · exact continuous_inr.comp (continuous_sigmaMk.comp (continuous_rightChainLabel L.1 hL))
    let Fp : Set (WMon d) := { w : WMon d | w.1.1 = p }
    have hFp_open : IsOpen Fp := by
      have hcont_fst : Continuous (fun w : WMon d => w.1.1) :=
        continuous_fst.comp continuous_subtype_val
      exact (@continuous_def _ _ _ ⊥ _).mp hcont_fst {p} trivial
    have hFp_eq : Set.range (wMonMk ∘ emb) = Fp := by
      ext w
      constructor
      · rintro ⟨⟨L, v⟩, rfl⟩
        change (evalRaw (emb ⟨L, v⟩)).1 = p
        simp only [emb]
        split_ifs with hL
        · change (0 : Fin d → ℕ) = p
          simpa [hL] using L.2.2
        · have hsum : ∀ (M : List (Fin d → ℕ)) (hM : M ≠ [])
              (u : Fin (M.length - 1) → UnitInterval),
              (evalTree (rightChainTree M hM u)).1 = M.sum := by
            intro M
            induction M with
            | nil => intro h; exact (h rfl).elim
            | cons a tl ih =>
                cases tl with
                | nil =>
                    intro _ _
                    simp [rightChainTree, rightChainShape, rightChainLabel, evalTree, evalShape]
                | cons b tl' =>
                    intro _ u
                    rw [rightChain_cons, evalTree_graft, evalTree_corolla]
                    dsimp only [graftEval]
                    rw [List.sum_cons, ih (List.cons_ne_nil _ _) _]
          exact (hsum L.1 hL v).trans L.2.2
      · intro hw
        rcases w.2 with ⟨r, hr⟩
        have hrel := wRel_reduceRaw r
        have hev : evalRaw (ofOptRChain (reduceRaw r)) = w.1 :=
          (evalRaw_wRel hrel).symm.trans hr
        cases hred : reduceRaw r with
        | none =>
            rw [hred] at hev
            have hp0 : p = 0 := hw.symm.trans (congrArg Prod.fst hev).symm
            let L0 : RShape p := ⟨[], fun _ h => absurd h List.not_mem_nil, hp0.symm⟩
            refine ⟨⟨L0, Fin.elim0⟩, ?_⟩
            apply Subtype.ext
            change evalRaw (emb ⟨L0, Fin.elim0⟩) = w.1
            simpa [emb, L0, ofOptRChain] using hev
        | some c =>
            rw [hred] at hev
            have hcsum : (rChainToShape c).sum = p := by
              have := congrArg Prod.fst hev
              rw [ofOptRChain, evalRaw_ofRChain, evalTree_ofRChain_fst] at this
              exact (rChainToShape_props c).2.1.trans (this.trans hw)
            let L : RShape p := ⟨rChainToShape c, (rChainToShape_props c).1, hcsum⟩
            refine ⟨⟨L, rChainEdges c⟩, ?_⟩
            apply Subtype.ext
            change evalRaw (emb ⟨L, rChainEdges c⟩) = w.1
            simp only [emb, L, dif_neg (rChainToShape_props c).2.2]
            rw [rightChain_eq_ofRChain c]
            exact hev
    have hcomp_closed : IsClosed (Fp \ U) := by
      have hpre_closed : IsClosed ((wMonMk ∘ emb) ⁻¹' Uᶜ) :=
        (hpre.preimage hemb).isClosed_compl
      have himg : (wMonMk ∘ emb) '' ((wMonMk ∘ emb) ⁻¹' Uᶜ) = Fp \ U := by
        rw [Set.image_preimage_eq_inter_range, hFp_eq, Set.inter_comm]
        rfl
      rw [← himg]
      exact (hpre_closed.isCompact.image ((continuous_wMonMk d).comp hemb)).isClosed
    refine ⟨Fp ∩ (Fp \ U)ᶜ, fun w hw => ?_, hFp_open.inter hcomp_closed.isOpen_compl,
      ⟨rfl, fun h => h.2 hzU⟩⟩
    by_contra hnu
    exact hw.2 ⟨hw.1, hnu⟩
  refine ⟨⟨TopologicalSpace.ext_iff.mpr hiff⟩,
    fun z : WMon d => z.2.imp fun r hr => Subtype.ext hr⟩

/-- `unaryOperad (WMon d)` is the Boardman-Vogt `W`-construction of `unaryOperad (MVec d)`. -/
private lemma isWConstruction_mvec (d : ℕ) :
    IsWConstruction (unaryOperad (MVec d)) (unaryOperad (WMon d)) := by
  let mk : ∀ n, WRaw (unaryOperad (MVec d)) n → UnaryOp (WMon d) n := fun n => match n with
    | 1 => wMonMk
    | 0 => fun r => absurd (wRaw_arity_eq_one r) (by decide)
    | _ + 2 => fun r => absurd (wRaw_arity_eq_one r) (by omega)
  refine ⟨⟨mk, ?_, ?_, rfl, ?_, ?_⟩⟩
  · intro n
    cases n with
    | zero =>
        let := wRawTop (unaryOperad (MVec d)) 0
        exact isQuotientMap_of_empty (fun r => absurd (wRaw_arity_eq_one r) (by decide))
          PEmpty.elim (mk 0)
    | succ n =>
        cases n with
        | zero => exact isQuotientMap_wMonMk d
        | succ n =>
            let := wRawTop (unaryOperad (MVec d)) (n + 2)
            exact isQuotientMap_of_empty (fun r => absurd (wRaw_arity_eq_one r) (by omega))
              PEmpty.elim (mk (n + 2))
  · intro n t₁ t₂
    have hn : n = 1 := wRaw_arity_eq_one t₁
    subst hn
    change wMonMk t₁ = wMonMk t₂ ↔ WRel (unaryOperad (MVec d)) t₁ t₂
    exact ⟨fun h => (evalRaw_eq_iff_wRel t₁ t₂).mp (congrArg Subtype.val h),
      fun h => Subtype.ext ((evalRaw_eq_iff_wRel t₁ t₂).mpr h)⟩
  · intro n t σ
    have hn : n = 1 := wRaw_arity_eq_one t
    subst hn
    change wMonMk (wRawAct t σ) = wMonMk t
    cases t with
    | inl h => rfl
    | inr tr => rfl
  · intro m n i t₁ t₂
    have h1 : m + 1 = 1 := wRaw_arity_eq_one t₁
    have h2 : n = 1 := wRaw_arity_eq_one t₂
    have hm0 : m = 0 := by omega
    subst hm0; subst h2
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
    subst hi
    apply Subtype.ext
    exact evalRaw_pcomp t₁ t₂

/-! ### Part 6: Indecomposable-commutation rigidity in `WMon d` vs `WMon 1 × WMon 1` -/

private def IsIndecomp {M : Type} [Monoid M] (x : M) : Prop :=
  x ≠ 1 ∧ ∀ u v : M, u * v = x → u = 1 ∨ v = 1

private lemma wMon_split_at_one {d : ℕ} (c : RChain d) (q : Fin d → ℕ)
    (hq : (evalTree (ofRChain c)).2 q = oneLen) :
    ∃ (c₁ c₂ : RChain d),
      wMonMk (wRawTree (ofRChain c₁)) * wMonMk (wRawTree (ofRChain c₂)) =
        wMonMk (wRawTree (ofRChain c)) := by
  revert q
  induction c with
  | single m hm =>
      intro q hq
      have : zeroLen = oneLen := hq
      have : (0 : ℝ) = 1 := congrArg Subtype.val this
      linarith
  | cons m hm l hl rest ih =>
      intro q hq
      rw [ofRChain, evalTree_graft, evalTree_corolla] at hq
      dsimp only [graftEval] at hq
      rw [maxLen_zero_left, maxLen_eq_one_iff] at hq
      rcases hq with hleft | hright
      · by_cases hqm : q = m
        · rw [if_pos hqm] at hleft
          refine ⟨.single m hm, rest, ?_⟩
          apply Subtype.ext
          change wMonMulRaw (evalRaw (wRawTree (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩)))
            (evalRaw (wRawTree (ofRChain rest))) = _
          rw [← evalRaw_pcomp]
          change evalRaw (wRawTree (wGraft (0 : Fin 1)
              (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩) oneLen (ofRChain rest))) =
            evalRaw (wRawTree (wGraft (0 : Fin 1)
              (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩) l (ofRChain rest)))
          rw [hleft]
        · rw [if_neg hqm] at hleft
          have : (0 : ℝ) = 1 := congrArg Subtype.val hleft
          linarith
      · by_cases hle : m ≤ q
        · rw [if_pos hle] at hright
          rcases ih (q - m) hright with ⟨c₁, c₂, hmul⟩
          refine ⟨.cons m hm l hl c₁, c₂, ?_⟩
          have h1 : wMonMk (wRawTree (ofRChain (.cons m hm l hl c₁))) *
              wMonMk (wRawTree (ofRChain c₂)) =
              wMonMk (wRawTree (wGraft (0 : Fin 1)
                (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩) l
                (wGraft (0 : Fin 1) (ofRChain c₁) oneLen (ofRChain c₂)))) := by
            apply Subtype.ext
            rw [show (wMonMk (wRawTree (ofRChain (.cons m hm l hl c₁))) *
              wMonMk (wRawTree (ofRChain c₂))).1 =
              evalRaw (wRawPcomp (0 : Fin 1) (wRawTree (ofRChain (.cons m hm l hl c₁)))
                (wRawTree (ofRChain c₂))) from (evalRaw_pcomp _ _).symm]
            exact evalRaw_wRel (WRel.ofTree (wTreeRel_seq1 _ _ _ l oneLen))
          have h2 : wMonMk (wRawTree (wGraft (0 : Fin 1) (ofRChain c₁) oneLen (ofRChain c₂))) =
              wMonMk (wRawTree (ofRChain rest)) := by
            rw [← hmul]
            apply Subtype.ext
            exact evalRaw_pcomp (wRawTree (ofRChain c₁)) (wRawTree (ofRChain c₂))
          rw [h1]
          apply Subtype.ext
          change evalRaw (wRawTree (wGraft (0 : Fin 1)
            (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩) l
            (wGraft (0 : Fin 1) (ofRChain c₁) oneLen (ofRChain c₂)))) =
            evalRaw (wRawTree (wGraft (0 : Fin 1)
              (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩) l (ofRChain rest)))
          have hev : evalTree (wGraft (0 : Fin 1) (ofRChain c₁) oneLen (ofRChain c₂)) =
              evalTree (ofRChain rest) := by
            have h2v : evalRaw (wRawTree (wGraft (0 : Fin 1) (ofRChain c₁) oneLen (ofRChain c₂))) =
                evalRaw (wRawTree (ofRChain rest)) := congrArg Subtype.val h2
            rw [evalRaw_ofRChain] at h2v
            have hraw : evalRaw (wRawTree (wGraft (0 : Fin 1) (ofRChain c₁) oneLen (ofRChain c₂))) =
                evalTree (wGraft (0 : Fin 1) (ofRChain c₁) oneLen (ofRChain c₂)) := by
              have hrc := wTreeRel_graftRChain c₁ oneLen c₂
              have hte := evalTree_wTreeRel hrc
              rw [evalRaw_wRel (WRel.ofTree hrc), evalRaw_ofRChain, ← hte]
            rw [← hraw, h2v]
          have ht : evalTree (wGraft (0 : Fin 1)
              (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩) l
              (wGraft (0 : Fin 1) (ofRChain c₁) oneLen (ofRChain c₂))) =
              evalTree (wGraft (0 : Fin 1) (wCorolla (P := unaryOperad (MVec d)) 1 ⟨m⟩) l
                (ofRChain rest)) := by
            rw [evalTree_graft, hev, ← evalTree_graft]
          simp only [evalRaw, wRawTree, ht]
        · rw [if_neg hle] at hright
          have : (0 : ℝ) = 1 := congrArg Subtype.val hright
          linarith

private lemma wMon_ne_one_of_rChain {d : ℕ} (c : RChain d) :
    wMonMk (wRawTree (ofRChain c)) ≠ (1 : WMon d) := by
  intro h
  have := congrArg (fun z : WMon d => z.1.1) h
  change (evalRaw (wRawTree (ofRChain c))).1 = 0 at this
  rw [evalRaw_ofRChain, evalTree_ofRChain_fst] at this
  exact rChainSum_ne_zero c this

private lemma wMon_indecomp_no_one {d : ℕ} {x : WMon d} (hx : IsIndecomp x) :
    ∀ q, x.1.2 q ≠ oneLen := by
  intro q hq
  rcases x with ⟨z, ⟨r, rfl⟩⟩
  have hrel := wRel_reduceRaw r
  have hev : evalRaw r = evalRaw (ofOptRChain (reduceRaw r)) := evalRaw_wRel hrel
  cases hred : reduceRaw r with
  | none =>
      rw [hred] at hev
      have h1 : (⟨evalRaw r, ⟨r, rfl⟩⟩ : WMon d) = (1 : WMon d) := by
        apply Subtype.ext; exact hev
      exact hx.1 h1
  | some c =>
      rw [hred, ofOptRChain, evalRaw_ofRChain] at hev
      have hq' : (evalRaw r).2 q = oneLen := hq
      rw [hev] at hq'
      rcases wMon_split_at_one c q hq' with ⟨c₁, c₂, hmul⟩
      have hmul' : wMonMk (wRawTree (ofRChain c₁)) * wMonMk (wRawTree (ofRChain c₂)) =
          ⟨evalRaw r, ⟨r, rfl⟩⟩ := by
        rw [hmul]
        apply Subtype.ext
        change evalRaw (wRawTree (ofRChain c)) = evalRaw r
        rw [evalRaw_ofRChain, ← hev]
      rcases hx.2 _ _ hmul' with h1 | h2
      · exact wMon_ne_one_of_rChain c₁ h1
      · exact wMon_ne_one_of_rChain c₂ h2

private lemma wMon_fst_ne_zero_of_ne_one {d : ℕ} {x : WMon d} (hx : x ≠ 1) : x.1.1 ≠ 0 := by
  intro h0
  apply hx
  rcases x with ⟨z, ⟨r, rfl⟩⟩
  apply Subtype.ext
  change evalRaw r = (0, fun _ => zeroLen)
  have hrel := wRel_reduceRaw r
  have hev := evalRaw_wRel hrel
  cases hred : reduceRaw r with
  | none => rw [hred] at hev; exact hev
  | some c =>
      rw [hred, ofOptRChain, evalRaw_ofRChain] at hev
      have := congrArg Prod.fst hev
      rw [evalTree_ofRChain_fst] at this
      exact (rChainSum_ne_zero c (this.symm.trans h0)).elim

/-- Key rigidity lemma: in `WMon d`, two indecomposable elements commute only if they are equal. -/
private lemma wMon_eq_of_indecomp_comm {d : ℕ} {x y : WMon d}
    (hx : IsIndecomp x) (hy : IsIndecomp y) (hcomm : x * y = y * x) : x = y := by
  have hx0 : x.1.1 ≠ 0 := wMon_fst_ne_zero_of_ne_one hx.1
  have hy0 : y.1.1 ≠ 0 := wMon_fst_ne_zero_of_ne_one hy.1
  have hxy_at_x : (x * y).1.2 x.1.1 = oneLen := by
    change (wMonMulRaw x.1 y.1).2 x.1.1 = oneLen
    dsimp only [wMonMulRaw]
    have hne : x.1.1 ≠ x.1.1 + y.1.1 := by
      intro h; apply hy0; funext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      omega
    rw [if_neg hx0, if_neg hy0]
    dsimp only
    rw [if_neg (by simp [hx0, hne]), if_pos rfl, maxLen_one_left, maxLen_one_right]
  have hyx_at_x : (y * x).1.2 x.1.1 = oneLen := by rw [← hcomm]; exact hxy_at_x
  have hfst : x.1.1 = y.1.1 := by
    change (wMonMulRaw y.1 x.1).2 x.1.1 = oneLen at hyx_at_x
    simp only [wMonMulRaw, if_neg hy0, if_neg hx0] at hyx_at_x
    by_cases hbd : x.1.1 = 0 ∨ x.1.1 = y.1.1 + x.1.1
    · rw [if_pos hbd] at hyx_at_x
      have : (0 : ℝ) = 1 := congrArg Subtype.val hyx_at_x; linarith
    · rw [if_neg hbd, maxLen_eq_one_iff, maxLen_eq_one_iff] at hyx_at_x
      rcases hyx_at_x with h1 | h2 | h3
      · exact (wMon_indecomp_no_one hy x.1.1 h1).elim
      · by_cases heq : x.1.1 = y.1.1
        · exact heq
        · rw [if_neg heq] at h2
          have : (0 : ℝ) = 1 := congrArg Subtype.val h2; linarith
      · by_cases hle : y.1.1 ≤ x.1.1
        · rw [if_pos hle] at h3
          exact (wMon_indecomp_no_one hx (x.1.1 - y.1.1) h3).elim
        · rw [if_neg hle] at h3
          have : (0 : ℝ) = 1 := congrArg Subtype.val h3; linarith
  apply Subtype.ext
  refine Prod.ext hfst (funext fun q => ?_)
  by_cases hq : q ≤ x.1.1
  · by_cases hbd : q = 0 ∨ q = x.1.1
    · have hbdry : ∀ (z : WMon d) (r : Fin d → ℕ), r = 0 ∨ r = z.1.1 → z.1.2 r = zeroLen := by
        rintro ⟨_, ⟨rw0, rfl⟩⟩ r hr
        cases rw0 with
        | inl _ => rfl
        | inr tr =>
            change r = 0 ∨ r = (evalTree tr).1 at hr
            dsimp only [evalRaw]
            rw [if_pos hr]
      rw [hbdry x q hbd, hbdry y q (hfst ▸ hbd)]
    · have hq0 : q ≠ 0 := fun h => hbd (Or.inl h)
      have hqx : q ≠ x.1.1 := fun h => hbd (Or.inr h)
      have hnot_ge : ¬ (x.1.1 ≤ q) := fun h => hqx (le_antisymm hq h)
      have hne_sum : q ≠ x.1.1 + y.1.1 := fun h =>
        hnot_ge (h ▸ fun i => Nat.le_add_right _ _)
      have hne_sum' : q ≠ y.1.1 + x.1.1 := fun h =>
        hnot_ge (h ▸ fun i => Nat.le_add_left _ _)
      have h1 : (x * y).1.2 q = x.1.2 q := by
        change (wMonMulRaw x.1 y.1).2 q = x.1.2 q
        simp only [wMonMulRaw, if_neg hx0, if_neg hy0]
        rw [if_neg (by simp [hq0, hne_sum]), if_neg hqx, if_neg hnot_ge,
          maxLen_zero_left, maxLen_zero_right]
      have h2 : (y * x).1.2 q = y.1.2 q := by
        change (wMonMulRaw y.1 x.1).2 q = y.1.2 q
        simp only [wMonMulRaw, if_neg hy0, if_neg hx0]
        rw [if_neg (by simp [hq0, hne_sum']), ← hfst, if_neg hqx, if_neg hnot_ge,
          maxLen_zero_left, maxLen_zero_right]
      rw [← h1, hcomm, h2]
  · have hq' : ¬ (q ≤ y.1.1) := hfst ▸ hq
    have hsupp : ∀ (z : WMon d) (r : Fin d → ℕ), ¬ (r ≤ z.1.1) → z.1.2 r = zeroLen := by
      rintro ⟨_, ⟨rw0, rfl⟩⟩ r hr
      cases rw0 with
      | inl _ => rfl
      | inr tr =>
          simp only [evalRaw] at hr ⊢
          split_ifs
          · rfl
          · exact evalShape_support tr.1 tr.2 r hr
    rw [hsupp x q hq, hsupp y q hq']

private def mvecEquiv : MVec 1 × MVec 1 ≃* MVec 2 where
  toFun p := ⟨![p.1.val 0, p.2.val 0]⟩
  invFun v := (⟨fun _ => v.val 0⟩, ⟨fun _ => v.val 1⟩)
  left_inv := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩
    refine Prod.ext (congrArg MVec.mk (funext fun i => ?_))
      (congrArg MVec.mk (funext fun i => ?_))
    · fin_cases i; rfl
    · fin_cases i; rfl
  right_inv := by
    rintro ⟨v⟩
    apply congrArg MVec.mk
    funext i; fin_cases i <;> rfl
  map_mul' := by
    rintro ⟨⟨a₁⟩, ⟨b₁⟩⟩ ⟨⟨a₂⟩, ⟨b₂⟩⟩
    apply congrArg MVec.mk
    funext i; fin_cases i <;> rfl

private lemma disproof_main :
    ¬ (∀ (P Q PQ WP WQ WPQ WPWQ : TopOperad),
        IsBVTensor P Q PQ →
        IsWConstruction P WP →
        IsWConstruction Q WQ →
        IsWConstruction PQ WPQ →
        IsBVTensor WP WQ WPWQ →
        Nonempty (TopOperadIso WPQ WPWQ)) := by
  intro hall
  let P := unaryOperad (MVec 1)
  let PQ := unaryOperad (MVec 2)
  let WP := unaryOperad (WMon 1)
  let WPQ := unaryOperad (WMon 2)
  let WPWQ := unaryOperad (WMon 1 × WMon 1)
  have hPQ : IsBVTensor P P PQ :=
    isBVTensor_of_iso (isBVTensor_unary (MVec 1) (MVec 1))
      (unaryIsoOfMulEquiv mvecEquiv continuous_of_discreteTopology continuous_of_discreteTopology)
  have hWP : IsWConstruction P WP := isWConstruction_mvec 1
  have hWPQ : IsWConstruction PQ WPQ := isWConstruction_mvec 2
  have hWPWQ : IsBVTensor WP WP WPWQ := isBVTensor_unary (WMon 1) (WMon 1)
  rcases hall P P PQ WP WP WPQ WPWQ hPQ hWP hWP hWPQ hWPWQ with ⟨iso⟩
  let e : WMon 1 × WMon 1 → WMon 2 := iso.invHom.map 1
  let f : WMon 2 → WMon 1 × WMon 1 := iso.toHom.map 1
  have he_mul : ∀ a b, e (a * b) = e a * e b :=
    fun a b => iso.invHom.map_pcomp (m := 0) (n := 1) (0 : Fin 1) a b
  have hf_mul : ∀ a b, f (a * b) = f a * f b :=
    fun a b => iso.toHom.map_pcomp (m := 0) (n := 1) (0 : Fin 1) a b
  have he_one : e 1 = 1 := iso.invHom.map_unit
  have hf_one : f 1 = 1 := iso.toHom.map_unit
  have hfe : ∀ x, f (e x) = x := fun x => iso.right_inv 1 x
  have hef : ∀ y, e (f y) = y := fun y => iso.left_inv 1 y
  let g1 : WMon 1 := wMonMk (wRawTree (wCorolla 1 ⟨fun _ => 1⟩))
  have hg1_fst : g1.1.1 0 = 1 := rfl
  have hg1_ne : g1 ≠ 1 := by
    intro h
    have := congrArg (fun z : WMon 1 => z.1.1 0) h
    exact Nat.one_ne_zero this
  have hmul_fst : ∀ a b : WMon 1, (a * b).1.1 0 = a.1.1 0 + b.1.1 0 := by
    intro a b
    change (wMonMulRaw a.1 b.1).1 0 = a.1.1 0 + b.1.1 0
    simp only [wMonMulRaw]
    split_ifs with h1 h2
    · rw [h1]; simp
    · rw [h2]; simp
    · rfl
  have hzero_eq_one : ∀ a : WMon 1, a.1.1 0 = 0 → a = 1 := by
    intro a ha
    by_contra hne
    have := wMon_fst_ne_zero_of_ne_one hne
    apply this; funext i; fin_cases i; exact ha
  let a : WMon 1 × WMon 1 := (g1, 1)
  let b : WMon 1 × WMon 1 := (1, g1)
  have ha_ind : IsIndecomp a := by
    refine ⟨fun h => hg1_ne (congrArg Prod.fst h), fun u v huv => ?_⟩
    have h2 : u.2.1.1 0 + v.2.1.1 0 = 0 := by
      rw [← hmul_fst]; exact congrArg (fun p : WMon 1 × WMon 1 => p.2.1.1 0) huv
    have hu2 : u.2 = 1 := hzero_eq_one u.2 (by omega)
    have hv2 : v.2 = 1 := hzero_eq_one v.2 (by omega)
    have h1 : u.1.1.1 0 + v.1.1.1 0 = 1 := by
      rw [← hmul_fst]; exact congrArg (fun p : WMon 1 × WMon 1 => p.1.1.1 0) huv
    rcases (by omega : u.1.1.1 0 = 0 ∨ v.1.1.1 0 = 0) with hu1 | hv1
    · exact Or.inl (Prod.ext (hzero_eq_one u.1 hu1) hu2)
    · exact Or.inr (Prod.ext (hzero_eq_one v.1 hv1) hv2)
  have hb_ind : IsIndecomp b := by
    refine ⟨fun h => hg1_ne (congrArg Prod.snd h), fun u v huv => ?_⟩
    have h1 : u.1.1.1 0 + v.1.1.1 0 = 0 := by
      rw [← hmul_fst]; exact congrArg (fun p : WMon 1 × WMon 1 => p.1.1.1 0) huv
    have hu1 : u.1 = 1 := hzero_eq_one u.1 (by omega)
    have hv1 : v.1 = 1 := hzero_eq_one v.1 (by omega)
    have h2 : u.2.1.1 0 + v.2.1.1 0 = 1 := by
      rw [← hmul_fst]; exact congrArg (fun p : WMon 1 × WMon 1 => p.2.1.1 0) huv
    rcases (by omega : u.2.1.1 0 = 0 ∨ v.2.1.1 0 = 0) with hu2 | hv2
    · exact Or.inl (Prod.ext hu1 (hzero_eq_one u.2 hu2))
    · exact Or.inr (Prod.ext hv1 (hzero_eq_one v.2 hv2))
  have he_ind : ∀ x : WMon 1 × WMon 1, IsIndecomp x → IsIndecomp (e x) := by
    intro x hx
    refine ⟨fun h => hx.1 (by rw [← hfe x, h, hf_one]), fun u v huv => ?_⟩
    have hfv : f u * f v = x := by rw [← hf_mul, huv, hfe]
    rcases hx.2 (f u) (f v) hfv with h1 | h2
    · exact Or.inl (by rw [← hef u, h1, he_one])
    · exact Or.inr (by rw [← hef v, h2, he_one])
  have hcomm : e a * e b = e b * e a := by
    rw [← he_mul, ← he_mul]
    exact congrArg e (Prod.ext (by simp [a, b]) (by simp [a, b]))
  have heq : e a = e b :=
    wMon_eq_of_indecomp_comm (he_ind a ha_ind) (he_ind b hb_ind) hcomm
  have hab : a = b := by rw [← hfe a, heq, hfe]
  exact hg1_ne (congrArg Prod.fst hab)

end

end MO205847Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_205847.main) :=
  MO205847Proof.disproof_main
