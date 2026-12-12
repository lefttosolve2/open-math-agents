import OMAStatements.S_mo_263147

/-!
# Proof of MathOverflow 263147: Abelian Ramified Covers of Elliptic Curves

Complete formal proof of `OMA.S_mo_263147.main` in four parts:
1. General Galois extension splitting criterion via 1-cocycles in `Z^1(G, Hom(Q, K))`.
2. Generalized Jacobian `J_D[n]` exact splitting criterion via the Weil pairing.
3. Mordell-Weil divisibility obstruction in `Z^s x T`.
4. Explicit `n = 2, r = 2` non-split witness and split control group over `G = Z/2Z`.
-/

namespace OMA.P_mo_263147

open OMA.S_mo_263147

/-! ### Elementary Group and AddCommGroup Helpers -/

private theorem add_right_cancel' {A : Type} [AddCommGroup A] {a b c : A}
    (h : a + c = b + c) : a = b := by
  have h1 := congrArg (· + -c) h
  rw [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at h1
  exact h1

private theorem neg_add_rev' {A : Type} [AddCommGroup A] (a b : A) :
    -(a + b) = -a + -b := by
  apply add_right_cancel' (c := a + b)
  rw [neg_add_cancel]
  rw [add_assoc, ← add_assoc (-b), add_comm (-b) a, add_assoc a, neg_add_cancel, add_zero,
    neg_add_cancel]

private theorem neg_neg' {A : Type} [AddCommGroup A] (a : A) : -(-a) = a := by
  apply add_right_cancel' (c := -a)
  rw [neg_add_cancel, add_neg_cancel]

private theorem add_map_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hf 0 0
  rw [add_zero] at h
  have h2 := congrArg (· + -(f 0)) h
  rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2.symm

private theorem add_map_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  apply add_right_cancel' (c := f x)
  rw [← hf (-x) x, neg_add_cancel, add_map_zero f hf, neg_add_cancel]

private theorem add_map_sub {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) (x y : A) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hf, add_map_neg f hf]

private theorem mul_inv_rev' {G : Type} [Group G] (g h : G) :
    (g * h)⁻¹ = h⁻¹ * g⁻¹ := by
  have h1 : (g * h) * (h⁻¹ * g⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc h h⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
  have h2 := congrArg ((g * h)⁻¹ * ·) h1
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h2
  exact h2.symm

private theorem addMap_ext {Q K : Type} [AddCommGroup Q] [AddCommGroup K]
    {f g : AddMap Q K} (h : ∀ q, f.toFun q = g.toFun q) : f = g := by
  cases f; cases g
  congr 1
  exact funext h

private theorem add_sub_sub_cancel {A : Type} [AddCommGroup A] (a b c : A) :
    (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    add_assoc, ← add_assoc (-b), neg_add_cancel, zero_add]

private theorem addMap_sub_apply {Q K : Type} [AddCommGroup Q] [AddCommGroup K]
    (f g : AddMap Q K) (q : Q) : (f - g).toFun q = f.toFun q - g.toFun q := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

private theorem sub_sub_sub_eq {A : Type} [AddCommGroup A] (a b c : A) :
    (a - c) - (b - c) = a - b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    neg_add_rev', neg_neg', add_assoc, ← add_assoc (-c),
    add_comm (-c) (-b), add_assoc (-b), neg_add_cancel, add_zero]

/-! ### Part 1: General Galois Extension Splitting Criterion -/

private theorem part1_splitting_criterion
    {G : Type} [Group G]
    {K E Q : Type} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    {GK : GaloisModule G K} {GE : GaloisModule G E} {GQ : GaloisModule G Q}
    (S : GaloisSES GK GE GQ) (A : AbelianSection S) :
    ∃ c : G → AddMap Q K,
      IsCocycle (homGaloisModule GQ GK) c ∧
      (IsGaloisSplit S ↔ IsCoboundary (homGaloisModule GQ GK) c) := by
  have hproj_defect : ∀ g q,
      S.proj.toFun (GE.act g (A.sec (GQ.act g⁻¹ q)) - A.sec q) = 0 := by
    intro g q
    rw [add_map_sub S.proj.toFun S.proj.map_add, S.proj.map_act, A.proj_sec, A.proj_sec,
      ← GQ.act_mul, mul_inv_cancel, GQ.act_one, sub_eq_add_neg, add_neg_cancel]
  let cFun : G → Q → K := fun g q =>
    Classical.choose ((S.exact_im_ker _).mp (hproj_defect g q))
  have hcFun : ∀ g q,
      S.inj.toFun (cFun g q) = GE.act g (A.sec (GQ.act g⁻¹ q)) - A.sec q :=
    fun g q => Classical.choose_spec ((S.exact_im_ker _).mp (hproj_defect g q))
  have hcFun_add : ∀ g x y, cFun g (x + y) = cFun g x + cFun g y := by
    intro g x y
    apply S.inj_injective
    rw [S.inj.map_add, hcFun, hcFun, hcFun, GQ.act_add, A.sec_add, GE.act_add, A.sec_add]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev']
    rw [add_assoc, ← add_assoc (GE.act g (A.sec (GQ.act g⁻¹ y))),
      add_comm (GE.act g (A.sec (GQ.act g⁻¹ y))) (-A.sec x),
      add_assoc (-A.sec x), ← add_assoc]
  let c : G → AddMap Q K := fun g => ⟨cFun g, hcFun_add g⟩
  refine ⟨c, ?_, ?_⟩
  · -- Cocycle condition
    intro g h
    apply addMap_ext
    intro q
    apply S.inj_injective
    change S.inj.toFun (cFun (g * h) q) =
      S.inj.toFun (GK.act g (cFun h (GQ.act g⁻¹ q)) + cFun g q)
    rw [S.inj.map_add, S.inj.map_act, hcFun, hcFun, hcFun]
    rw [add_map_sub (GE.act g) (GE.act_add g), ← GE.act_mul, ← GQ.act_mul, ← mul_inv_rev']
    exact (add_sub_sub_cancel _ _ _).symm
  · -- IsGaloisSplit S <-> IsCoboundary (homGaloisModule GQ GK) c
    constructor
    · -- (->)
      rintro ⟨s, hs⟩
      have hproj_diff : ∀ q, S.proj.toFun (A.sec q - s.toFun q) = 0 := by
        intro q
        rw [add_map_sub S.proj.toFun S.proj.map_add, A.proj_sec, hs, sub_eq_add_neg, add_neg_cancel]
      let mFun : Q → K := fun q =>
        Classical.choose ((S.exact_im_ker _).mp (hproj_diff q))
      have hmFun : ∀ q, S.inj.toFun (mFun q) = A.sec q - s.toFun q :=
        fun q => Classical.choose_spec ((S.exact_im_ker _).mp (hproj_diff q))
      have hmFun_add : ∀ x y, mFun (x + y) = mFun x + mFun y := by
        intro x y
        apply S.inj_injective
        rw [S.inj.map_add, hmFun, hmFun, hmFun, A.sec_add, s.map_add]
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev']
        rw [add_assoc, ← add_assoc (A.sec y), add_comm (A.sec y) (-s.toFun x),
          add_assoc (-s.toFun x), ← add_assoc]
      refine ⟨⟨mFun, hmFun_add⟩, ?_⟩
      intro g
      apply addMap_ext
      intro q
      apply S.inj_injective
      rw [addMap_sub_apply]
      change S.inj.toFun (cFun g q) =
        S.inj.toFun (GK.act g (mFun (GQ.act g⁻¹ q)) - mFun q)
      rw [add_map_sub S.inj.toFun S.inj.map_add, S.inj.map_act, hcFun, hmFun, hmFun]
      rw [add_map_sub (GE.act g) (GE.act_add g), ← s.map_act, ← GQ.act_mul,
        mul_inv_cancel, GQ.act_one]
      exact (sub_sub_sub_eq _ _ _).symm
    · -- (<-)
      rintro ⟨m, hm⟩
      let sFun : Q → E := fun q => A.sec q - S.inj.toFun (m.toFun q)
      have hsFun_add : ∀ x y, sFun (x + y) = sFun x + sFun y := by
        intro x y
        dsimp only [sFun]
        rw [A.sec_add, m.map_add, S.inj.map_add]
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev']
        rw [add_assoc, ← add_assoc (A.sec y), add_comm (A.sec y) (-S.inj.toFun (m.toFun x)),
          add_assoc (-S.inj.toFun (m.toFun x)), ← add_assoc]
      have hsFun_act : ∀ g q, sFun (GQ.act g q) = GE.act g (sFun q) := by
        intro g q
        dsimp only [sFun]
        have h1 : (c g).toFun (GQ.act g q) =
            GK.act g (m.toFun (GQ.act g⁻¹ (GQ.act g q))) - m.toFun (GQ.act g q) := by
          have h0 := congrArg (fun f : AddMap Q K => f.toFun (GQ.act g q)) (hm g)
          rw [addMap_sub_apply] at h0
          exact h0
        rw [← GQ.act_mul, inv_mul_cancel, GQ.act_one] at h1
        have h2 := congrArg S.inj.toFun h1
        change S.inj.toFun (cFun g (GQ.act g q)) =
          S.inj.toFun (GK.act g (m.toFun q) - m.toFun (GQ.act g q)) at h2
        rw [hcFun, ← GQ.act_mul, inv_mul_cancel, GQ.act_one] at h2
        rw [add_map_sub S.inj.toFun S.inj.map_add, S.inj.map_act] at h2
        rw [add_map_sub (GE.act g) (GE.act_add g)]
        -- From GE.act g (A.sec q) - A.sec (GQ.act g q) = GE.act g (S.inj (m q)) - S.inj (m (GQ.act g q)),
        -- deduce A.sec (GQ.act g q) - S.inj (m (GQ.act g q)) = GE.act g (A.sec q) - GE.act g (S.inj (m q)).
        have h3 := congrArg (· + (A.sec (GQ.act g q) - GE.act g (S.inj.toFun (m.toFun q)))) h2
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg] at h3
        have hL :
            (GE.act g (A.sec q) + -A.sec (GQ.act g q)) +
              (A.sec (GQ.act g q) + -GE.act g (S.inj.toFun (m.toFun q))) =
            GE.act g (A.sec q) - GE.act g (S.inj.toFun (m.toFun q)) := by
          rw [sub_eq_add_neg, add_assoc, ← add_assoc (-A.sec (GQ.act g q)),
            neg_add_cancel, zero_add]
        have hR :
            (GE.act g (S.inj.toFun (m.toFun q)) + -S.inj.toFun (m.toFun (GQ.act g q))) +
              (A.sec (GQ.act g q) + -GE.act g (S.inj.toFun (m.toFun q))) =
            A.sec (GQ.act g q) - S.inj.toFun (m.toFun (GQ.act g q)) := by
          rw [sub_eq_add_neg, add_comm (GE.act g (S.inj.toFun (m.toFun q))) _,
            add_assoc, add_comm (A.sec (GQ.act g q)) _, ← add_assoc (GE.act g (S.inj.toFun (m.toFun q))),
            add_neg_cancel, zero_add, add_comm]
        rw [hL, hR] at h3
        exact h3.symm
      refine ⟨⟨sFun, hsFun_add, hsFun_act⟩, ?_⟩
      intro q
      dsimp only [sFun]
      rw [add_map_sub S.proj.toFun S.proj.map_add, A.proj_sec]
      have h0 : S.proj.toFun (S.inj.toFun (m.toFun q)) = 0 :=
        (S.exact_im_ker _).mpr ⟨m.toFun q, rfl⟩
      rw [h0, sub_eq_add_neg]
      have hz : -(0 : Q) = 0 := by
        apply add_right_cancel' (c := (0 : Q))
        rw [neg_add_cancel, add_zero]
      rw [hz, add_zero]

/-! ### Part 2: Generalized Jacobian Splitting Criterion via Weil Pairing -/

private theorem part2_genjac_splitting
    {G : Type} [Group G]
    {E μ : Type} [AddCommGroup E] [AddCommGroup μ]
    {GE : GaloisModule G E} {Gμ : GaloisModule G μ}
    (W : WeilPairingSystem GE Gμ) (k : Nat)
    (κ : Fin k → G → E) (hκ : ∀ j, IsCocycle GE (κ j)) :
    (Nonempty (AbelianSection (genJacSES W k κ hκ))) ∧
    (k = 0 → IsGaloisSplit (genJacSES W k κ hκ)) ∧
    (IsGaloisSplit (genJacSES W k κ hκ) ↔ ∀ j : Fin k, IsCoboundary GE (κ j)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Always abelian-split
    exact ⟨{
      sec := fun e => (fun _ => 0, e)
      sec_add := fun _ _ => Prod.ext (funext fun _ => (add_zero 0).symm) rfl
      proj_sec := fun _ => rfl }⟩
  · -- Always G-split when k = 0 (r = 1)
    intro hk
    subst hk
    refine ⟨{
      toFun := fun e => (fun j => Fin.elim0 j, e)
      map_add := fun _ _ => Prod.ext (funext fun j => Fin.elim0 j) rfl
      map_act := fun _ _ => Prod.ext (funext fun j => Fin.elim0 j) rfl }, fun _ => rfl⟩
  · -- Exact splitting criterion
    constructor
    · -- (->)
      rintro ⟨s, hs⟩ j
      let fj : AddMap E μ :=
        { toFun := fun x => (s.toFun x).1 j
          map_add := fun x y => congrFun (congrArg Prod.fst (s.map_add x y)) j }
      rcases W.nondeg_surj fj with ⟨R, hR⟩
      refine ⟨-R, ?_⟩
      intro g
      have hpair : ∀ y : E, W.pair y R = W.pair y (GE.act g R + κ j g) := by
        intro y
        have hact := congrFun (congrArg Prod.fst (s.map_act g (GE.act g⁻¹ y))) j
        have hproj : (s.toFun (GE.act g⁻¹ y)).2 = GE.act g⁻¹ y := hs (GE.act g⁻¹ y)
        change (s.toFun (GE.act g (GE.act g⁻¹ y))).1 j =
          Gμ.act g ((s.toFun (GE.act g⁻¹ y)).1 j) +
            W.pair (GE.act g (s.toFun (GE.act g⁻¹ y)).2) (κ j g) at hact
        rw [hproj, ← GE.act_mul, mul_inv_cancel, GE.act_one] at hact
        have hR' : ∀ x, W.pair x R = (s.toFun x).1 j := hR
        rw [← hR' y, ← hR' (GE.act g⁻¹ y)] at hact
        rw [W.pair_equiv g, ← GE.act_mul, mul_inv_cancel, GE.act_one, ← W.pair_add_right] at hact
        exact hact
      have hR_eq : R = GE.act g R + κ j g := W.nondeg_inj _ _ hpair
      have hneg : GE.act g (-R) = -GE.act g R := add_map_neg (GE.act g) (GE.act_add g) R
      rw [sub_eq_add_neg, hneg, neg_neg']
      have h1 := congrArg (-GE.act g R + ·) hR_eq
      rw [← add_assoc, neg_add_cancel, zero_add] at h1
      exact h1.symm
    · -- (<-)
      intro hcob
      let R : Fin k → E := fun j => Classical.choose (hcob j)
      have hR : ∀ j g, κ j g = GE.act g (R j) - R j :=
        fun j => Classical.choose_spec (hcob j)
      refine ⟨{
        toFun := fun x => (fun j => W.pair x (-R j), x)
        map_add := fun x y => Prod.ext (funext fun j => W.pair_add_left x y (-R j)) rfl
        map_act := fun g x => by
          apply Prod.ext
          · funext j
            change W.pair (GE.act g x) (-R j) =
              Gμ.act g (W.pair x (-R j)) + W.pair (GE.act g x) (κ j g)
            rw [W.pair_equiv g, ← W.pair_add_right, hR j g]
            have hneg : GE.act g (-R j) = -GE.act g (R j) :=
              add_map_neg (GE.act g) (GE.act_add g) (R j)
            rw [hneg, sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]
          · rfl }, fun _ => rfl⟩

/-! ### Part 3: Mordell-Weil Divisibility Obstruction -/

private theorem natMul_zero {A : Type} [AddCommGroup A] : ∀ n : Nat, natMul n (0 : A) = 0
  | 0 => rfl
  | n + 1 => by simp only [natMul, natMul_zero n, add_zero]

private theorem part3_divisibility_obstruction
    (s : Nat) (T : Type) [AddCommGroup T] (M : Nat) (hM : 0 < M)
    (hT : ∀ t : T, natMul M t = 0)
    (p : (Fin s → Int) × T) :
    (∀ n : Nat, 0 < n → ∃ q : (Fin s → Int) × T,
      (∀ i, p.1 i = (n : Int) * q.1 i) ∧ p.2 = natMul n q.2) ↔
    (∀ i, p.1 i = 0) ∧ p.2 = 0 := by
  constructor
  · intro hdiv
    constructor
    · intro i
      let n : Nat := (p.1 i).natAbs + 1
      have hn : 0 < n := Nat.succ_pos _
      rcases hdiv n hn with ⟨q, hq1, _⟩
      have hpi := hq1 i
      have habs : (p.1 i).natAbs = n * (q.1 i).natAbs := by
        have h1 := congrArg Int.natAbs hpi
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
        exact h1
      have hq0 : (q.1 i).natAbs = 0 := by
        cases hqn : (q.1 i).natAbs with
        | zero => rfl
        | succ m =>
          rw [hqn] at habs
          have hge : n ≤ n * (m + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos m)
          omega
      have hqz : q.1 i = 0 := Int.natAbs_eq_zero.mp hq0
      rw [hpi, hqz, Int.mul_zero]
    · rcases hdiv M hM with ⟨q, _, hq2⟩
      rw [hq2, hT q.2]
  · rintro ⟨h1, h2⟩ n _
    refine ⟨(fun _ => 0, 0), ?_, ?_⟩
    · intro i
      rw [h1 i, Int.mul_zero]
    · rw [h2, natMul_zero]

/-! ### Part 4: Explicit `n = 2, r = 2` Non-Split Witness and Split Control Group -/

private abbrev boolGroup : Group Bool where
  mul := xor
  mul_assoc := by decide
  one := false
  one_mul := by decide
  mul_one := by decide
  inv := id
  inv_mul_cancel := by decide

private abbrev boolAddCommGroup : AddCommGroup Bool where
  add := xor
  add_assoc := by decide
  zero := false
  zero_add := by decide
  add_zero := by decide
  nsmul n b := if n % 2 = 0 then false else b
  nsmul_zero b := by cases b <;> rfl
  nsmul_succ n b := by
    change (if (n + 1) % 2 = 0 then false else b) = xor (if n % 2 = 0 then false else b) b
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      cases b <;> simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      cases b <;> simp [h, h1]
  neg := id
  zsmul z b := if z.natAbs % 2 = 0 then false else b
  zsmul_zero' b := by cases b <;> rfl
  zsmul_succ' n b := by
    change (if (n + 1) % 2 = 0 then false else b) = xor (if n % 2 = 0 then false else b) b
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      cases b <;> simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      cases b <;> simp [h, h1]
  zsmul_neg' n b := by
    cases b <;>
    · change (if (Int.negSucc n).natAbs % 2 = 0 then false else _) =
        id (if (Int.ofNat (n + 1)).natAbs % 2 = 0 then false else _)
      rfl
  neg_add_cancel := by decide
  add_comm := by decide

private theorem part4_explicit_witness :
    ∃ (G : Type) (_ : Group G)
      (E : Type) (_ : AddCommGroup E)
      (μ : Type) (_ : AddCommGroup μ)
      (GE : GaloisModule G E) (Gμ : GaloisModule G μ)
      (W : WeilPairingSystem GE Gμ)
      (κ_nonsplit κ_split : Fin 1 → G → E)
      (h_ns : ∀ j, IsCocycle GE (κ_nonsplit j))
      (h_sp : ∀ j, IsCocycle GE (κ_split j)),
      ¬ IsGaloisSplit (genJacSES W 1 κ_nonsplit h_ns) ∧
      IsGaloisSplit (genJacSES W 1 κ_split h_sp) := by
  let _ : Group Bool := boolGroup
  let _ : AddCommGroup Bool := boolAddCommGroup
  let GE : GaloisModule Bool (Bool × Bool) :=
    { act := fun _ x => x
      act_one := fun _ => rfl
      act_mul := fun _ _ _ => rfl
      act_add := fun _ _ _ => rfl }
  let Gμ : GaloisModule Bool Bool :=
    { act := fun _ x => x
      act_one := fun _ => rfl
      act_mul := fun _ _ _ => rfl
      act_add := fun _ _ _ => rfl }
  let W : WeilPairingSystem GE Gμ :=
    { pair := fun a b => xor (a.1 && b.2) (a.2 && b.1)
      pair_add_left := fun x₁ x₂ y => by
        rcases x₁ with ⟨a₁, a₂⟩; rcases x₂ with ⟨b₁, b₂⟩; rcases y with ⟨c₁, c₂⟩
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl
      pair_add_right := fun x y₁ y₂ => by
        rcases x with ⟨a₁, a₂⟩; rcases y₁ with ⟨b₁, b₂⟩; rcases y₂ with ⟨c₁, c₂⟩
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl
      pair_alt := fun x => by
        rcases x with ⟨a₁, a₂⟩
        cases a₁ <;> cases a₂ <;> rfl
      pair_equiv := fun _ _ _ => rfl
      nondeg_inj := fun y₁ y₂ h => by
        have h1 := h (false, true)
        have h2 := h (true, false)
        rcases y₁ with ⟨a₁, a₂⟩; rcases y₂ with ⟨b₁, b₂⟩
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all
      nondeg_surj := fun f => by
        refine ⟨(f.toFun (false, true), f.toFun (true, false)), ?_⟩
        intro x
        have h0 : f.toFun (false, false) = false := add_map_zero f.toFun f.map_add
        have h11 : f.toFun (true, true) =
            xor (f.toFun (true, false)) (f.toFun (false, true)) := by
          have h := f.map_add (true, false) (false, true)
          exact h
        rcases x with ⟨a, b⟩
        cases a <;> cases b
        · exact h0.symm
        · dsimp only
          cases f.toFun (false, true) <;> rfl
        · dsimp only
          cases f.toFun (true, false) <;> rfl
        · dsimp only
          rw [h11]
          cases f.toFun (true, false) <;> cases f.toFun (false, true) <;> rfl }
  let κ_nonsplit : Fin 1 → Bool → Bool × Bool := fun _ g => (g, false)
  let κ_split : Fin 1 → Bool → Bool × Bool := fun _ _ => (false, false)
  have h_ns : ∀ j, IsCocycle GE (κ_nonsplit j) := by
    intro _ g h
    cases g <;> cases h <;> rfl
  have h_sp : ∀ j, IsCocycle GE (κ_split j) := by
    intro _ g h
    cases g <;> cases h <;> rfl
  refine ⟨Bool, boolGroup, Bool × Bool, prodGroup Bool Bool, Bool, boolAddCommGroup,
    GE, Gμ, W, κ_nonsplit, κ_split, h_ns, h_sp, ?_, ?_⟩
  · -- Non-split witness
    intro hsplit
    have hcob := ((part2_genjac_splitting W 1 κ_nonsplit h_ns).2.2.mp hsplit) ⟨0, Nat.zero_lt_one⟩
    rcases hcob with ⟨m, hm⟩
    have ht := hm true
    have htriv : GE.act true m - m = (false, false) := by
      rcases m with ⟨a, b⟩
      cases a <;> cases b <;> rfl
    rw [htriv] at ht
    exact Bool.noConfusion (congrArg Prod.fst ht)
  · -- Split control group
    apply (part2_genjac_splitting W 1 κ_split h_sp).2.2.mpr
    intro _
    refine ⟨(false, false), ?_⟩
    intro _
    rfl

end OMA.P_mo_263147

theorem OMA.solution : type_of% @OMA.S_mo_263147.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ K E Q _ _ _ GK GE GQ S A
    exact OMA.P_mo_263147.part1_splitting_criterion S A
  · intro G _ E μ _ _ GE Gμ W k κ hκ
    exact OMA.P_mo_263147.part2_genjac_splitting W k κ hκ
  · intro s T _ M hM hT p
    exact OMA.P_mo_263147.part3_divisibility_obstruction s T M hM hT p
  · exact OMA.P_mo_263147.part4_explicit_witness
