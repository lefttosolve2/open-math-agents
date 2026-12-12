import OMAStatements.S_mo_263147
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel

/- The crux is the section obstruction with its specified image.
  For every {G : Type} [Group G]
    {K E Q : Type} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    {GK : GaloisModule G K} {GE : GaloisModule G E} {GQ : GaloisModule G Q}
    (S : GaloisSES GK GE GQ) (s : AbelianSection S),
    ∃ c : G → AddMap Q K,
      (∀ (g : G) (q : Q),
        S.inj.toFun ((c g).toFun q) = GE.act g (s.sec (GQ.act g⁻¹ q)) - s.sec q) ∧
      IsCocycle (homGaloisModule GQ GK) c ∧
      (IsGaloisSplit S ↔ IsCoboundary (homGaloisModule GQ GK) c).
-/

open OMA.S_mo_263147

private theorem addMap_ext {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f g : AddMap A B} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

private theorem addMap_sub_apply {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f g : AddMap A B) (a : A) : (f - g).toFun a = f.toFun a - g.toFun a := by
  simp only [sub_eq_add_neg]
  rfl

section Extension

variable {G : Type} [Group G]
variable {K E Q : Type} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
variable {GK : GaloisModule G K} {GE : GaloisModule G E} {GQ : GaloisModule G Q}

private def actionAddHom (GE : GaloisModule G E) (g : G) : E →+ E :=
  AddMonoidHom.mk' (GE.act g) (GE.act_add g)

private theorem action_sub (g : G) (x y : E) :
    GE.act g (x - y) = GE.act g x - GE.act g y :=
  map_sub (actionAddHom GE g) x y

private theorem action_neg (g : G) (x : E) :
    GE.act g (-x) = -GE.act g x :=
  map_neg (actionAddHom GE g) x

private theorem galoisHom_sub {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {GA : GaloisModule G A} {GB : GaloisModule G B} (f : GaloisHom GA GB) (x y : A) :
    f.toFun (x - y) = f.toFun x - f.toFun y :=
  map_sub (AddMonoidHom.mk' f.toFun f.map_add) x y

private noncomputable def kernelLift (S : GaloisSES GK GE GQ) (f : AddMap Q E)
    (hf : ∀ q, S.proj.toFun (f.toFun q) = 0) : AddMap Q K where
  toFun q := Classical.choose ((S.exact_im_ker (f.toFun q)).mp (hf q))
  map_add q r := by
    apply S.inj_injective
    rw [S.inj.map_add]
    rw [Classical.choose_spec ((S.exact_im_ker _).mp (hf (q + r))),
      Classical.choose_spec ((S.exact_im_ker _).mp (hf q)),
      Classical.choose_spec ((S.exact_im_ker _).mp (hf r)), f.map_add]

private theorem kernelLift_spec (S : GaloisSES GK GE GQ) (f : AddMap Q E)
    (hf : ∀ q, S.proj.toFun (f.toFun q) = 0) (q : Q) :
    S.inj.toFun ((kernelLift S f hf).toFun q) = f.toFun q :=
  Classical.choose_spec ((S.exact_im_ker (f.toFun q)).mp (hf q))

private theorem extensionObstruction (S : GaloisSES GK GE GQ) (s : AbelianSection S) :
    ∃ c : G → AddMap Q K,
      (∀ g q, S.inj.toFun ((c g).toFun q) = GE.act g (s.sec (GQ.act g⁻¹ q)) - s.sec q) ∧
      IsCocycle (homGaloisModule GQ GK) c ∧
      (IsGaloisSplit S ↔ IsCoboundary (homGaloisModule GQ GK) c) := by
  let d (g : G) : AddMap Q E :=
    ⟨fun q => GE.act g (s.sec (GQ.act g⁻¹ q)) - s.sec q, fun q r => by
      rw [GQ.act_add, s.sec_add, GE.act_add, s.sec_add, add_sub_add_comm]⟩
  have hd (g : G) (q : Q) : S.proj.toFun ((d g).toFun q) = 0 := by
    change S.proj.toFun (GE.act g (s.sec (GQ.act g⁻¹ q)) - s.sec q) = 0
    rw [galoisHom_sub, S.proj.map_act, s.proj_sec, s.proj_sec, ← GQ.act_mul,
      mul_inv_cancel, GQ.act_one, sub_self]
  let c (g : G) := kernelLift S (d g) (hd g)
  have hc (g : G) (q : Q) : S.inj.toFun ((c g).toFun q) =
      GE.act g (s.sec (GQ.act g⁻¹ q)) - s.sec q :=
    kernelLift_spec S (d g) (hd g) q
  refine ⟨c, hc, ?_, ?_⟩
  · intro g h
    apply addMap_ext
    intro q
    apply S.inj_injective
    change S.inj.toFun ((c (g * h)).toFun q) =
      S.inj.toFun (GK.act g ((c h).toFun (GQ.act g⁻¹ q)) + (c g).toFun q)
    rw [S.inj.map_add, S.inj.map_act, hc, hc, hc, mul_inv_rev, GQ.act_mul,
      GE.act_mul, action_sub]
    abel
  · constructor
    · rintro ⟨t, ht⟩
      let f : AddMap Q E :=
        ⟨fun q => s.sec q - t.toFun q, fun q r => by
          rw [s.sec_add, t.map_add, add_sub_add_comm]⟩
      have hf (q : Q) : S.proj.toFun (f.toFun q) = 0 := by
        change S.proj.toFun (s.sec q - t.toFun q) = 0
        rw [galoisHom_sub, s.proj_sec, ht, sub_self]
      let m := kernelLift S f hf
      have hm (q : Q) : S.inj.toFun (m.toFun q) = s.sec q - t.toFun q :=
        kernelLift_spec S f hf q
      refine ⟨m, fun g => addMap_ext fun q => S.inj_injective _ _ ?_⟩
      rw [addMap_sub_apply]
      change S.inj.toFun ((c g).toFun q) =
        S.inj.toFun (GK.act g (m.toFun (GQ.act g⁻¹ q)) - m.toFun q)
      rw [galoisHom_sub, S.inj.map_act, hc, hm, hm, action_sub, ← t.map_act,
        ← GQ.act_mul, mul_inv_cancel, GQ.act_one]
      abel
    · rintro ⟨m, hm⟩
      have hw (g : G) (q : Q) :
          GE.act g (s.sec (GQ.act g⁻¹ q)) - s.sec q =
          GE.act g (S.inj.toFun (m.toFun (GQ.act g⁻¹ q))) - S.inj.toFun (m.toFun q) := by
        have h := congrArg (fun f : AddMap Q K => S.inj.toFun (f.toFun q)) (hm g)
        rw [addMap_sub_apply] at h
        change S.inj.toFun ((c g).toFun q) =
          S.inj.toFun (GK.act g (m.toFun (GQ.act g⁻¹ q)) - m.toFun q) at h
        rw [hc, galoisHom_sub, S.inj.map_act] at h
        exact h
      refine ⟨⟨fun q => s.sec q - S.inj.toFun (m.toFun q), ?_, ?_⟩, ?_⟩
      · intro q r
        rw [s.sec_add, m.map_add, S.inj.map_add, add_sub_add_comm]
      · intro g q
        have h := hw g (GQ.act g q)
        rw [← GQ.act_mul, inv_mul_cancel, GQ.act_one] at h
        rw [action_sub]
        calc
          _ = (GE.act g (s.sec q) - (GE.act g (s.sec q) - s.sec (GQ.act g q))) -
                S.inj.toFun (m.toFun (GQ.act g q)) := by abel
          _ = _ := by rw [h]; abel
      · intro q
        change S.proj.toFun (s.sec q - S.inj.toFun (m.toFun q)) = q
        rw [galoisHom_sub, s.proj_sec, (S.exact_im_ker _).mpr ⟨_, rfl⟩, sub_zero]

end Extension

section GeneralizedJacobian

variable {G : Type} [Group G]
variable {E μ : Type} [AddCommGroup E] [AddCommGroup μ]
variable {GE : GaloisModule G E} {Gμ : GaloisModule G μ}
variable (W : WeilPairingSystem GE Gμ) (k : Nat)
variable (κ : Fin k → G → E) (hκ : ∀ j, IsCocycle GE (κ j))

private def genJacSection : AbelianSection (genJacSES W k κ hκ) where
  sec x := (fun _ => 0, x)
  sec_add _ _ := Prod.ext (funext fun _ => (zero_add (0 : μ)).symm) rfl
  proj_sec _ := rfl

private theorem genJacSplitIff :
    IsGaloisSplit (genJacSES W k κ hκ) ↔ ∀ j : Fin k, IsCoboundary GE (κ j) := by
  constructor
  · rintro ⟨t, ht⟩ j
    let f : AddMap E μ :=
      ⟨fun x => (t.toFun x).1 j, fun x y =>
        congrArg (fun p : GenJacTotal μ E k => p.1 j) (t.map_add x y)⟩
    obtain ⟨y, hy⟩ := W.nondeg_surj f
    have hpair (g : G) (x : E) :
        W.pair (GE.act g x) y = W.pair (GE.act g x) (GE.act g y + κ j g) := by
      have h := congrArg (fun p : GenJacTotal μ E k => p.1 j) (t.map_act g x)
      change f.toFun (GE.act g x) =
        Gμ.act g (f.toFun x) + W.pair (GE.act g (t.toFun x).2) (κ j g) at h
      have hx : (t.toFun x).2 = x := ht x
      rw [← hy, ← hy, W.pair_equiv, hx, ← W.pair_add_right] at h
      exact h
    refine ⟨-y, fun g => ?_⟩
    have he : y = GE.act g y + κ j g := W.nondeg_inj _ _ fun x => by
      have h := hpair g (GE.act g⁻¹ x)
      rwa [← GE.act_mul, mul_inv_cancel, GE.act_one] at h
    rw [action_neg]
    calc
      κ j g = (GE.act g y + κ j g) - GE.act g y := by abel
      _ = _ := by rw [← he]; abel
  · intro h
    choose m hm using h
    refine ⟨⟨fun x => (fun j => W.pair x (-m j), x), ?_, ?_⟩, fun _ => rfl⟩
    · intro x y
      exact Prod.ext (funext fun j => W.pair_add_left x y (-m j)) rfl
    · intro g x
      apply Prod.ext
      · funext j
        change W.pair (GE.act g x) (-m j) =
          Gμ.act g (W.pair x (-m j)) + W.pair (GE.act g x) (κ j g)
        rw [W.pair_equiv, ← W.pair_add_right, hm j g, action_neg]
        congr 1
        abel
      · rfl

end GeneralizedJacobian

private theorem natMul_zero_arg {T : Type} [AddCommGroup T] (n : Nat) :
    natMul n (0 : T) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natMul, ih, add_zero]

private theorem int_zero_of_all_multiples (a : Int)
    (h : ∀ n : Nat, 0 < n → ∃ b : Int, a = (n : Int) * b) : a = 0 := by
  obtain ⟨b, hb⟩ := h a.natAbs.succ (Nat.zero_lt_succ _)
  by_cases hz : b = 0
  · simpa only [hz, mul_zero] using hb
  · have habs := congrArg Int.natAbs hb
    rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hpos : 0 < b.natAbs := Int.natAbs_pos.mpr hz
    have hle : a.natAbs.succ ≤ a.natAbs := calc
      a.natAbs.succ ≤ a.natAbs.succ * b.natAbs := Nat.le_mul_of_pos_right _ hpos
      _ = a.natAbs := habs.symm
    exact (Nat.not_succ_le_self _ hle).elim

private def trivialAction (G A : Type) [Group G] [AddCommGroup A] : GaloisModule G A where
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl

private def integerPairing :
    WeilPairingSystem (trivialAction (Multiplicative Int) (Int × Int))
      (trivialAction (Multiplicative Int) Int) where
  pair x y := x.1 * y.2 - x.2 * y.1
  pair_add_left x z y := by
    change (x.1 + z.1) * y.2 - (x.2 + z.2) * y.1 =
      (x.1 * y.2 - x.2 * y.1) + (z.1 * y.2 - z.2 * y.1)
    rw [add_mul, add_mul]
    abel
  pair_add_right x y z := by
    change x.1 * (y.2 + z.2) - x.2 * (y.1 + z.1) =
      (x.1 * y.2 - x.2 * y.1) + (x.1 * z.2 - x.2 * z.1)
    rw [mul_add, mul_add]
    abel
  pair_alt x := by rw [mul_comm x.1 x.2, sub_self]
  pair_equiv _ _ _ := rfl
  nondeg_inj y z h := by
    apply Prod.ext
    · have h₁ := h (0, 1)
      change 0 * y.2 - 1 * y.1 = 0 * z.2 - 1 * z.1 at h₁
      simpa only [zero_mul, one_mul, zero_sub, neg_inj] using h₁
    · have h₂ := h (1, 0)
      change 1 * y.2 - 0 * y.1 = 1 * z.2 - 0 * z.1 at h₂
      simpa only [zero_mul, one_mul, sub_zero] using h₂
  nondeg_surj f := by
    let F := AddMonoidHom.mk' f.toFun f.map_add
    have h₁ (a : Int) : f.toFun (a, 0) = a * f.toFun (1, 0) := by
      have h := map_zsmul F a (1, 0)
      change f.toFun (a * (1 : Int), a * (0 : Int)) = a * f.toFun (1, 0) at h
      simpa only [mul_one, mul_zero] using h
    have h₂ (b : Int) : f.toFun (0, b) = b * f.toFun (0, 1) := by
      have h := map_zsmul F b (0, 1)
      change f.toFun (b * (0 : Int), b * (1 : Int)) = b * f.toFun (0, 1) at h
      simpa only [mul_one, mul_zero] using h
    refine ⟨(-f.toFun (0, 1), f.toFun (1, 0)), fun x => ?_⟩
    have h := f.map_add (x.1, 0) (0, x.2)
    change f.toFun (x.1 + 0, 0 + x.2) = f.toFun (x.1, 0) + f.toFun (0, x.2) at h
    rw [add_zero, zero_add, h₁, h₂] at h
    change x.1 * f.toFun (1, 0) - x.2 * (-f.toFun (0, 1)) = f.toFun x
    rw [mul_neg, sub_neg_eq_add, ← h]

theorem OMA.solution : type_of% @OMA.S_mo_263147.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ K E Q _ _ _ GK GE GQ S s
    obtain ⟨c, _, hc, hs⟩ := extensionObstruction S s
    exact ⟨c, hc, hs⟩
  · intro G _ E μ _ _ GE Gμ W k κ hκ
    refine ⟨⟨genJacSection W k κ hκ⟩, ?_, genJacSplitIff W k κ hκ⟩
    rintro rfl
    exact (genJacSplitIff W 0 κ hκ).mpr fun j => Fin.elim0 j
  · intro s T _ M hM hT p
    constructor
    · intro h
      refine ⟨fun i => int_zero_of_all_multiples (p.1 i) ?_, ?_⟩
      · intro n hn
        obtain ⟨q, hq, _⟩ := h n hn
        exact ⟨q.1 i, hq i⟩
      · obtain ⟨q, _, hq⟩ := h M hM
        exact hq.trans (hT q.2)
    · rintro ⟨hfree, htors⟩ n _
      refine ⟨(fun _ => 0, 0), fun i => (hfree i).trans (mul_zero _).symm, ?_⟩
      exact htors.trans (natMul_zero_arg n).symm
  · let GE := trivialAction (Multiplicative Int) (Int × Int)
    let Gμ := trivialAction (Multiplicative Int) Int
    let κns : Fin 1 → Multiplicative Int → Int × Int := fun _ g => (g.toAdd, 0)
    let κsp : Fin 1 → Multiplicative Int → Int × Int := fun _ _ => 0
    have hns : ∀ j, IsCocycle GE (κns j) := by
      intro j g h
      change (g.toAdd + h.toAdd, (0 : Int)) = (h.toAdd + g.toAdd, (0 : Int) + 0)
      exact Prod.ext (add_comm _ _) (zero_add _).symm
    have hsp : ∀ j, IsCocycle GE (κsp j) := by
      intro j g h
      exact (zero_add (0 : Int × Int)).symm
    refine ⟨Multiplicative Int, inferInstance, Int × Int, inferInstance, Int, inferInstance,
      GE, Gμ, integerPairing, κns, κsp, hns, hsp, ?_, ?_⟩
    · intro hs
      obtain ⟨m, hm⟩ := (genJacSplitIff integerPairing 1 κns hns).mp hs 0
      have h := congrArg Prod.fst (hm (Multiplicative.ofAdd (1 : Int)))
      change 1 = (m - m).1 at h
      rw [sub_self, show (0 : Int × Int).1 = 0 from rfl] at h
      exact one_ne_zero h
    · apply (genJacSplitIff integerPairing 1 κsp hsp).mpr
      intro j
      refine ⟨0, fun g => ?_⟩
      change (0 : Int × Int) = 0 - 0
      rw [sub_zero]
