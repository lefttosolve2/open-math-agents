import OMAStatements.S_mo_173313

/-!
# Constructive Proof of MathOverflow 173313

Zero `Classical.choice` (`[propext, Quot.sound]`), pure `Mathlib.Init` (inherited from statement).
-/

namespace OMA.P_mo_173313

open OMA.S_mo_173313

/-! ### Part 1: Strict isomorphism `M_n(R) ≅ End_R(n_+ ∧ R)` -/

private theorem cast_pt (R : GradedPointedRing) {a b : Nat} (h : a = b) :
    cast (congrArg R.Level h) (R.pt a) = R.pt b := by
  cases h
  rfl

private theorem cast_wedge_base (R : GradedPointedRing) (n : Nat) {a b : Nat} (h : a = b) :
    cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) h)
      (WedgeElem.base (n := n) (X := R.Level a) (ptX := R.pt a)) =
    WedgeElem.base := by
  cases h
  rfl

private theorem cast_wedge_summand (R : GradedPointedRing) (n : Nat) {a b : Nat} (h : a = b)
    (i : Fin n) (x : R.Level a) (hx : x ≠ R.pt a) :
    cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) h)
      (WedgeElem.summand i x hx) =
    WedgeElem.summand i (cast (congrArg R.Level h) x)
      (fun heq => hx (by cases h; exact heq)) := by
  cases h
  rfl

private theorem cast_ne_pt (R : GradedPointedRing) {a b : Nat} (h : a = b)
    {x : R.Level a} (hx : x ≠ R.pt a) :
    cast (congrArg R.Level h) x ≠ R.pt b := by
  cases h
  exact hx

private theorem freeModEnd_ext {R : GradedPointedRing} {n k : Nat}
    {dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m)}
    {φ ψ : FreeModEnd R n k dec}
    (h : ∀ {l : Nat} (w : WedgeElem n (R.Level l) (R.pt l)), φ.act w = ψ.act w) :
    φ = ψ := by
  cases φ with | mk a1 b1 r1 =>
  cases ψ with | mk a2 b2 r2 =>
  have ha : @a1 = @a2 := by
    funext l w
    exact h w
  subst ha
  rfl

private def evalFreeModEnd {R : GradedPointedRing} {n k : Nat}
    {dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m)}
    (h1 : R.unit ≠ R.pt 0)
    (φ : FreeModEnd R n k dec) : MonomialMat R n k :=
  fun j =>
    cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) (Nat.add_zero k))
      (φ.act (WedgeElem.summand j R.unit h1))

private def extendMonomialMat {R : GradedPointedRing} {n k : Nat}
    (dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m))
    (f : MonomialMat R n k) : FreeModEnd R n k dec where
  act := fun {l} w =>
    match w with
    | WedgeElem.base => WedgeElem.base
    | WedgeElem.summand i r _ =>
      match f i with
      | WedgeElem.base => WedgeElem.base
      | WedgeElem.summand i' s _ =>
        match dec (R.mul s r) with
        | isTrue _ => WedgeElem.base
        | isFalse hne => WedgeElem.summand i' (R.mul s r) hne
  map_base := fun {_} => rfl
  right_linear := fun {l m} i x _ y _ => by
    dsimp only
    cases hfi : f i with
    | base => rfl
    | summand i' s hs =>
      dsimp only
      cases h1 : dec (R.mul s x) with
      | isTrue hsx =>
        have hzero : R.mul s (R.mul x y) = R.pt (k + (l + m)) := by
          rw [← R.mul_assoc s x y, hsx, R.mul_pt_left, cast_pt R (Nat.add_assoc k l m)]
        cases h2 : dec (R.mul s (R.mul x y)) with
        | isTrue _ => rfl
        | isFalse hne => exact absurd hzero hne
      | isFalse hsx =>
        dsimp only
        have hassoc : cast (congrArg R.Level (Nat.add_assoc k l m)) (R.mul (R.mul s x) y) =
            R.mul s (R.mul x y) := R.mul_assoc s x y
        cases h2 : dec (R.mul s (R.mul x y)) with
        | isTrue hp =>
          cases h3 : dec (cast (congrArg R.Level (Nat.add_assoc k l m)) (R.mul (R.mul s x) y)) with
          | isTrue _ => rfl
          | isFalse hne => exact absurd (hassoc.trans hp) hne
        | isFalse hne =>
          cases h3 : dec (cast (congrArg R.Level (Nat.add_assoc k l m)) (R.mul (R.mul s x) y)) with
          | isTrue hp => exact absurd (hassoc.symm.trans hp) hne
          | isFalse hne2 =>
            dsimp only
            congr 1
            exact hassoc.symm

private theorem eval_extend_eq {R : GradedPointedRing} {n k : Nat}
    (dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m))
    (h1 : R.unit ≠ R.pt 0) (f : MonomialMat R n k) :
    evalFreeModEnd h1 (extendMonomialMat dec f) = f := by
  funext j
  unfold evalFreeModEnd extendMonomialMat
  dsimp only
  cases hfj : f j with
  | base => exact cast_wedge_base R n (Nat.add_zero k)
  | summand i' s hs =>
    dsimp only
    have hmul : R.mul s R.unit = s := R.mul_unit s
    cases hd : dec (R.mul s R.unit) with
    | isTrue hpt => exact absurd (hmul.symm.trans hpt) hs
    | isFalse hne =>
      rw [cast_wedge_summand R n (Nat.add_zero k)]
      congr 1

private theorem extend_eval_eq {R : GradedPointedRing} {n k : Nat}
    (dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m))
    (h1 : R.unit ≠ R.pt 0) (φ : FreeModEnd R n k dec) :
    extendMonomialMat dec (evalFreeModEnd h1 φ) = φ := by
  apply freeModEnd_ext
  intro l w
  cases w with
  | base => exact φ.map_base.symm
  | summand j x hx =>
    have hux : cast (congrArg R.Level (Nat.zero_add l)) (R.mul R.unit x) = x := R.unit_mul x
    have hux_ne : R.mul R.unit x ≠ R.pt (0 + l) := by
      intro hpt
      have := congrArg (cast (congrArg R.Level (Nat.zero_add l))) hpt
      rw [hux, cast_pt R (Nat.zero_add l)] at this
      exact hx this
    have hrl := φ.right_linear j R.unit h1 x hux_ne
    have hcast_eq :
        cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) (Nat.add_zero k))
          (φ.act (WedgeElem.summand j R.unit h1)) =
        φ.act (WedgeElem.summand j R.unit h1) := rfl
    have harg_eq :
        cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) (Nat.zero_add l))
          (WedgeElem.summand j (R.mul R.unit x) hux_ne) =
        WedgeElem.summand j x hx := by
      rw [cast_wedge_summand R n (Nat.zero_add l)]
      congr 1
    have hact_cast :
        ∀ (a b : Nat) (hab : a = b) (u : WedgeElem n (R.Level a) (R.pt a)),
          φ.act (cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) hab) u) =
          cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) (congrArg (k + ·) hab))
            (φ.act u) := by
      intro a b hab u
      cases hab
      rfl
    have hφx : φ.act (WedgeElem.summand j x hx) =
        cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) (congrArg (k + ·) (Nat.zero_add l)))
          (φ.act (WedgeElem.summand j (R.mul R.unit x) hux_ne)) := by
      rw [← harg_eq, hact_cast (0 + l) l (Nat.zero_add l)]
    rw [hφx, hrl]
    unfold extendMonomialMat evalFreeModEnd
    dsimp only
    rw [hcast_eq]
    cases hφ1 : φ.act (WedgeElem.summand j R.unit h1) with
    | base =>
      exact (cast_wedge_base R n (congrArg (k + ·) (Nat.zero_add l))).symm
    | summand i' s hs =>
      dsimp only
      have hcast_id :
          cast (congrArg R.Level (congrArg (k + ·) (Nat.zero_add l)))
            (cast (congrArg R.Level (Nat.add_assoc k 0 l)) (R.mul s x)) =
          R.mul s x := by
        have h1eq : (k + 0) + l = k + l := rfl
        have h2eq : k + (0 + l) = k + l := congrArg (k + ·) (Nat.zero_add l)
        have hcomp :
            ∀ (a b c : Nat) (h1 : a = b) (h2 : b = c) (z : R.Level a),
              cast (congrArg R.Level h2) (cast (congrArg R.Level h1) z) =
              cast (congrArg R.Level (h1.trans h2)) z := by
          intro a b c h1 h2 z; cases h1; cases h2; rfl
        rw [hcomp _ _ _ (Nat.add_assoc k 0 l) h2eq (R.mul s x)]
        rfl
      cases hd1 : dec (R.mul s x) with
      | isTrue hpt =>
        have hpt2 : cast (congrArg R.Level (Nat.add_assoc k 0 l)) (R.mul s x) =
            R.pt (k + (0 + l)) := by
          rw [hpt, cast_pt R (Nat.add_assoc k 0 l)]
        cases hd2 : dec (cast (congrArg R.Level (Nat.add_assoc k 0 l)) (R.mul s x)) with
        | isTrue _ =>
          exact (cast_wedge_base R n (congrArg (k + ·) (Nat.zero_add l))).symm
        | isFalse hne2 => exact absurd hpt2 hne2
      | isFalse hne1 =>
        have hne2 : cast (congrArg R.Level (Nat.add_assoc k 0 l)) (R.mul s x) ≠
            R.pt (k + (0 + l)) := cast_ne_pt R (Nat.add_assoc k 0 l) hne1
        cases hd2 : dec (cast (congrArg R.Level (Nat.add_assoc k 0 l)) (R.mul s x)) with
        | isTrue hpt2 => exact absurd hpt2 hne2
        | isFalse _ =>
          dsimp only
          rw [cast_wedge_summand R n (congrArg (k + ·) (Nat.zero_add l))]
          congr 1
          exact hcast_id.symm

private theorem freeModEndComp_eq_monomialMul {R : GradedPointedRing} {n k l : Nat}
    (dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m))
    (h1 : R.unit ≠ R.pt 0)
    (φ : FreeModEnd R n k dec) (ψ : FreeModEnd R n l dec) :
    freeModEndComp φ ψ h1 =
      monomialMul R n dec (evalFreeModEnd h1 φ) (evalFreeModEnd h1 ψ) := by
  have hφ : φ = extendMonomialMat dec (evalFreeModEnd h1 φ) :=
    (extend_eval_eq dec h1 φ).symm
  funext j
  unfold freeModEndComp monomialMul
  dsimp only
  have hcast_l :
      cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) (Nat.add_zero l))
        (ψ.act (WedgeElem.summand j R.unit h1)) =
      ψ.act (WedgeElem.summand j R.unit h1) := rfl
  have hψ_eval : evalFreeModEnd h1 ψ j = ψ.act (WedgeElem.summand j R.unit h1) := hcast_l
  have hφ_act : φ.act (ψ.act (WedgeElem.summand j R.unit h1)) =
      (extendMonomialMat dec (evalFreeModEnd h1 φ)).act (ψ.act (WedgeElem.summand j R.unit h1)) := by
    rw [← hφ]
  rw [hψ_eval, hφ_act]
  unfold extendMonomialMat
  dsimp only
  cases hψj : ψ.act (WedgeElem.summand j R.unit h1) with
  | base =>
    rw [cast_wedge_base R n (Nat.add_assoc k l 0).symm, cast_wedge_base R n (Nat.add_zero (k + l))]
  | summand i r hr =>
    dsimp only
    cases hφi : evalFreeModEnd h1 φ i with
    | base =>
      rw [cast_wedge_base R n (Nat.add_assoc k l 0).symm, cast_wedge_base R n (Nat.add_zero (k + l))]
    | summand i' s hs =>
      dsimp only
      cases hd : dec (R.mul s r) with
      | isTrue _ =>
        rw [cast_wedge_base R n (Nat.add_assoc k l 0).symm, cast_wedge_base R n (Nat.add_zero (k + l))]
      | isFalse hne =>
        rw [cast_wedge_summand R n (Nat.add_assoc k l 0).symm,
          cast_wedge_summand R n (Nat.add_zero (k + l))]
        rfl

private theorem part1_strict_iso (R : GradedPointedRing) (n : Nat)
    (dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m))
    (h1 : R.unit ≠ R.pt 0) :
    ∃ (toMon : ∀ {k : Nat}, FreeModEnd R n k dec → MonomialMat R n k)
      (ofMon : ∀ {k : Nat}, MonomialMat R n k → FreeModEnd R n k dec),
      (∀ {k : Nat} (φ : FreeModEnd R n k dec), ofMon (toMon φ) = φ) ∧
      (∀ {k : Nat} (f : MonomialMat R n k), toMon (ofMon f) = f) ∧
      (∀ {k l : Nat} (φ : FreeModEnd R n k dec) (ψ : FreeModEnd R n l dec),
        freeModEndComp φ ψ h1 = monomialMul R n dec (toMon φ) (toMon ψ)) ∧
      (∀ j : Fin n, (ofMon (monomialOne R n h1)).act (WedgeElem.summand j R.unit h1) =
        WedgeElem.summand j (R.mul R.unit R.unit) (by rw [R.mul_unit]; exact h1)) := by
  refine ⟨fun φ => evalFreeModEnd h1 φ, fun f => extendMonomialMat dec f,
    fun φ => extend_eval_eq dec h1 φ,
    fun f => eval_extend_eq dec h1 f,
    fun φ ψ => freeModEndComp_eq_monomialMul dec h1 φ ψ, ?_⟩
  intro j
  unfold extendMonomialMat monomialOne
  dsimp only
  cases hd : dec (R.mul R.unit R.unit) with
  | isTrue hpt =>
    rw [R.mul_unit] at hpt
    exact absurd hpt h1
  | isFalse _ => rfl

/-! ### Part 2: Column-monomial vs full matrices -/

private theorem part2_monomial_vs_full (R : GradedPointedRing) (n k : Nat) :
    (∀ f g : MonomialMat R n k, wedgeToFullMat R n k f = wedgeToFullMat R n k g → f = g) ∧
    (2 ≤ n → (∃ r : R.Level k, r ≠ R.pt k) →
      ∃ A : FullMat R n k, ∀ f : MonomialMat R n k, wedgeToFullMat R n k f ≠ A) := by
  constructor
  · intro f g hfg
    funext j
    cases hfj : f j with
    | base =>
      cases hgj : g j with
      | base => rfl
      | summand i₂ r₂ hr₂ =>
        have h := congrFun (congrFun hfg i₂) j
        unfold wedgeToFullMat at h
        rw [hfj, hgj] at h; dsimp only at h; rw [if_pos rfl] at h
        exact absurd h.symm hr₂
    | summand i₁ r₁ hr₁ =>
      cases hgj : g j with
      | base =>
        have h := congrFun (congrFun hfg i₁) j
        unfold wedgeToFullMat at h
        rw [hfj, hgj] at h; dsimp only at h; rw [if_pos rfl] at h
        exact absurd h hr₁
      | summand i₂ r₂ hr₂ =>
        have h := congrFun (congrFun hfg i₁) j
        unfold wedgeToFullMat at h
        rw [hfj, hgj] at h; dsimp only at h; rw [if_pos rfl] at h
        refine Decidable.byCases (p := i₁ = i₂) (fun hi => ?_) (fun hi => ?_)
        · subst hi
          rw [if_pos rfl] at h
          subst h
          rfl
        · rw [if_neg hi] at h
          exact absurd h hr₁
  · intro hn ⟨r, hr⟩
    refine ⟨fun _ _ => r, ?_⟩
    intro f hfeq
    let j0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
    let j1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hn⟩
    have hj01 : j0 ≠ j1 := fun h => by
      have hv : (0 : Nat) = 1 := congrArg Fin.val h
      exact Nat.noConfusion hv
    cases hfj : f j0 with
    | base =>
      have h := congrFun (congrFun hfeq j0) j0
      unfold wedgeToFullMat at h
      rw [hfj] at h
      exact hr h.symm
    | summand i' s _ =>
      refine Decidable.byCases (p := j0 = i') (fun heq => ?_) (fun hne => ?_)
      · have hne1 : j1 ≠ i' := fun h1 => hj01 (heq.trans h1.symm)
        have h := congrFun (congrFun hfeq j1) j0
        unfold wedgeToFullMat at h
        rw [hfj] at h; dsimp only at h; rw [if_neg hne1] at h
        exact hr h.symm
      · have h := congrFun (congrFun hfeq j0) j0
        unfold wedgeToFullMat at h
        rw [hfj] at h; dsimp only at h; rw [if_neg hne] at h
        exact hr h.symm

/-! ### Part 3: Homotopical equivalence zig-zag in `EnrichedHomModel` -/

private theorem part3_homotopy_zigzag (M : EnrichedHomModel) (W P : M.Obj) (j : M.Hom W P)
    (hj : M.WeakEquiv j) :
    (M.Cofibrant W → M.Fibrant W → M.Cofibrant P → M.Fibrant P →
      SpecZigZag M (M.MapSpec W W) (M.MapSpec P P)) ∧
    (∀ (Wf Pc : M.Obj) (j' : M.Hom Wf P) (l : M.Hom W Pc),
      M.Cofibrant W → M.Fibrant Wf → M.Cofibrant Pc → M.Fibrant P →
      M.WeakEquiv j' → M.WeakEquiv l →
      SpecZigZag M (M.MapSpec W Wf) (M.MapSpec Pc P)) := by
  constructor
  · intro hWc hWf hPc hPf
    exact ⟨M.MapSpec W P, M.postMap j, M.preMap j,
      M.postMap_we j hWc hWf hPf hj,
      M.preMap_we j hWc hPc hPf hj⟩
  · intro Wf Pc j' l hWc hWff hPcc hPf hj' hl
    exact ⟨M.MapSpec W P, M.postMap j', M.preMap l,
      M.postMap_we j' hWc hWff hPf hj',
      M.preMap_we l hWc hPcc hPf hl⟩

/-! ### Part 4: Discrete additive witness `IntVecEnd n ≅ Mat_{n×n}(Z)` -/

private def eVec {n : Nat} (j : Fin n) : Fin n → Int :=
  fun r => if r = j then 1 else 0

private def truncVec {n : Nat} (v : Fin n → Int) (m : Nat) : Fin n → Int :=
  fun r => if r.val < m then v r else 0

private theorem intSumAux_add {n : Nat} (f g : Fin n → Int) :
    ∀ (m : Nat) (hm : m ≤ n),
      intSumAux (fun k => f k + g k) m hm = intSumAux f m hm + intSumAux g m hm
  | 0, _ => rfl
  | m + 1, hm => by
    change intSumAux (fun k => f k + g k) m (Nat.le_of_succ_le hm) + (f ⟨m, hm⟩ + g ⟨m, hm⟩) =
      (intSumAux f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩) +
      (intSumAux g m (Nat.le_of_succ_le hm) + g ⟨m, hm⟩)
    rw [intSumAux_add f g m (Nat.le_of_succ_le hm)]
    rw [Int.add_assoc, Int.add_assoc]
    congr 1
    rw [← Int.add_assoc, Int.add_comm (intSumAux g m _) (f ⟨m, hm⟩), Int.add_assoc]

private theorem intSumAux_smul {n : Nat} (c : Int) (f : Fin n → Int) :
    ∀ (m : Nat) (hm : m ≤ n),
      intSumAux (fun k => c * f k) m hm = c * intSumAux f m hm
  | 0, _ => (Int.mul_zero c).symm
  | m + 1, hm => by
    change intSumAux (fun k => c * f k) m (Nat.le_of_succ_le hm) + c * f ⟨m, hm⟩ =
      c * (intSumAux f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩)
    rw [intSumAux_smul c f m (Nat.le_of_succ_le hm), Int.mul_add]

private theorem intSumAux_congr {n : Nat} {f g : Fin n → Int} :
    ∀ (m : Nat) (hm : m ≤ n), (∀ k : Fin n, k.val < m → f k = g k) →
      intSumAux f m hm = intSumAux g m hm
  | 0, _, _ => rfl
  | m + 1, hm, h => by
    change intSumAux f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩ =
      intSumAux g m (Nat.le_of_succ_le hm) + g ⟨m, hm⟩
    rw [intSumAux_congr m (Nat.le_of_succ_le hm) (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h ⟨m, hm⟩ (Nat.lt_succ_self m)]

private theorem intSumAux_basis {n : Nat} (f : Fin n → Int) (j : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n),
      intSumAux (fun k => f k * eVec j k) m hm = if j.val < m then f j else 0
  | 0, _ => by
    change 0 = if j.val < 0 then f j else 0
    rw [if_neg (Nat.not_lt_zero j.val)]
  | m + 1, hm => by
    change intSumAux (fun k => f k * eVec j k) m (Nat.le_of_succ_le hm) +
        f ⟨m, hm⟩ * eVec j ⟨m, hm⟩ = _
    rw [intSumAux_basis f j m (Nat.le_of_succ_le hm)]
    refine Decidable.byCases (p := j.val < m) (fun hlt => ?_) (fun hlt => ?_)
    · have hne : (⟨m, hm⟩ : Fin n) ≠ j := fun h => by
        have hv : m = j.val := congrArg Fin.val h
        exact Nat.lt_irrefl m (hv ▸ hlt)
      have he0 : eVec j ⟨m, hm⟩ = 0 := if_neg hne
      rw [he0, Int.mul_zero, Int.add_zero, if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
    · refine Decidable.byCases (p := j.val = m) (fun heq => ?_) (fun hne => ?_)
      · have hfeq : (⟨m, hm⟩ : Fin n) = j := Fin.ext heq.symm
        have he1 : eVec j ⟨m, hm⟩ = 1 := if_pos hfeq
        rw [he1, Int.mul_one, hfeq, if_neg hlt, Int.zero_add,
          if_pos (heq ▸ Nat.lt_succ_self m)]
      · have hne' : (⟨m, hm⟩ : Fin n) ≠ j := fun h => hne (congrArg Fin.val h).symm
        have he0 : eVec j ⟨m, hm⟩ = 0 := if_neg hne'
        have hnotlt : ¬ j.val < m + 1 := fun h => by
          cases Nat.lt_succ_iff_lt_or_eq.mp h with
          | inl h1 => exact hlt h1
          | inr h2 => exact hne h2
        rw [he0, Int.mul_zero, Int.add_zero, if_neg hlt, if_neg hnotlt]

private theorem intVecEnd_map_zero {n : Nat} (T : IntVecEnd n) (i : Fin n) :
    T.toFun (fun _ => 0) i = 0 := by
  have h0 : (fun _ : Fin n => (0 : Int)) = (fun j => (0 : Int) * (0 : Int)) := by
    funext _; exact (Int.zero_mul 0).symm
  rw [h0, T.map_smul 0 (fun _ => 0) i, Int.zero_mul]

private theorem intVecEnd_trunc {n : Nat} (T : IntVecEnd n) (v : Fin n → Int) (i : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n),
      T.toFun (truncVec v m) i = intSumAux (fun k => T.toFun (eVec k) i * v k) m hm
  | 0, _ => by
    have hz : truncVec v 0 = (fun _ => 0) := by
      funext r
      change (if r.val < 0 then v r else 0) = 0
      rw [if_neg (Nat.not_lt_zero r.val)]
    rw [hz]
    exact intVecEnd_map_zero T i
  | m + 1, hm => by
    have hsplit : truncVec v (m + 1) =
        fun r => truncVec v m r + v ⟨m, hm⟩ * eVec ⟨m, hm⟩ r := by
      funext r
      unfold truncVec eVec
      refine Decidable.byCases (p := r.val < m) (fun hlt => ?_) (fun hlt => ?_)
      · have hne : r ≠ ⟨m, hm⟩ := fun h => by
          have hv : r.val = m := congrArg Fin.val h
          exact Nat.lt_irrefl m (hv ▸ hlt)
        rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt, if_neg hne, Int.mul_zero, Int.add_zero]
      · refine Decidable.byCases (p := r = ⟨m, hm⟩) (fun heq => ?_) (fun hne => ?_)
        · have hv : r.val = m := congrArg Fin.val heq
          rw [if_pos (hv ▸ Nat.lt_succ_self m), if_neg hlt, if_pos heq,
            Int.mul_one, Int.zero_add, heq]
        · have hnotlt : ¬ r.val < m + 1 := fun h => by
            cases Nat.lt_succ_iff_lt_or_eq.mp h with
            | inl h1 => exact hlt h1
            | inr h2 => exact hne (Fin.ext h2)
          rw [if_neg hnotlt, if_neg hlt, if_neg hne, Int.mul_zero, Int.add_zero]
    rw [hsplit, T.map_add, T.map_smul, intVecEnd_trunc T v i m (Nat.le_of_succ_le hm),
      Int.mul_comm (v ⟨m, hm⟩)]
    rfl

private theorem intVecEnd_apply {n : Nat} (T : IntVecEnd n) (v : Fin n → Int) (i : Fin n) :
    T.toFun v i = intSumAux (fun k => T.toFun (eVec k) i * v k) n (Nat.le_refl n) := by
  have hfull : truncVec v n = v := by
    funext r
    change (if r.val < n then v r else 0) = v r
    rw [if_pos r.isLt]
  have h := intVecEnd_trunc T v i n (Nat.le_refl n)
  rw [hfull] at h
  exact h

private theorem intVecEnd_ext {n : Nat} {T₁ T₂ : IntVecEnd n}
    (h : T₁.toFun = T₂.toFun) : T₁ = T₂ := by
  cases T₁; cases T₂; dsimp only at h; subst h; rfl

private theorem part4_discrete_witness (n : Nat) :
    ∃ (toMat : IntVecEnd n → (Fin n → Fin n → Int))
      (ofMat : (Fin n → Fin n → Int) → IntVecEnd n),
      (∀ T : IntVecEnd n, ofMat (toMat T) = T) ∧
      (∀ A : Fin n → Fin n → Int, toMat (ofMat A) = A) ∧
      (∀ T₁ T₂ : IntVecEnd n,
        toMat
          { toFun := fun v => T₁.toFun (T₂.toFun v)
            map_add := fun u v i => by
              have h2 : T₂.toFun (fun j => u j + v j) =
                  (fun j => T₂.toFun u j + T₂.toFun v j) :=
                funext (fun j => T₂.map_add u v j)
              rw [h2]; exact T₁.map_add (T₂.toFun u) (T₂.toFun v) i
            map_smul := fun c u i => by
              have h2 : T₂.toFun (fun j => c * u j) =
                  (fun j => c * T₂.toFun u j) :=
                funext (fun j => T₂.map_smul c u j)
              rw [h2]; exact T₁.map_smul c (T₂.toFun u) i } =
        intMatMul (toMat T₁) (toMat T₂)) := by
  let toMat : IntVecEnd n → (Fin n → Fin n → Int) := fun T i j => T.toFun (eVec j) i
  let ofMat : (Fin n → Fin n → Int) → IntVecEnd n := fun A =>
    { toFun := fun v i => intSumAux (fun k => A i k * v k) n (Nat.le_refl n)
      map_add := fun u v i => by
        have h : (fun k => A i k * (u k + v k)) = (fun k => A i k * u k + A i k * v k) :=
          funext (fun k => Int.mul_add (A i k) (u k) (v k))
        rw [h, intSumAux_add]
      map_smul := fun c u i => by
        have h : (fun k => A i k * (c * u k)) = (fun k => c * (A i k * u k)) :=
          funext (fun k => by rw [← Int.mul_assoc, Int.mul_comm (A i k) c, Int.mul_assoc])
        rw [h, intSumAux_smul] }
  refine ⟨toMat, ofMat, ?_, ?_, ?_⟩
  · intro T
    apply intVecEnd_ext
    funext v i
    exact (intVecEnd_apply T v i).symm
  · intro A
    funext i j
    change intSumAux (fun k => A i k * eVec j k) n (Nat.le_refl n) = A i j
    rw [intSumAux_basis (fun k => A i k) j n (Nat.le_refl n), if_pos j.isLt]
  · intro T₁ T₂
    funext i j
    change T₁.toFun (T₂.toFun (eVec j)) i =
      intSumAux (fun k => T₁.toFun (eVec k) i * T₂.toFun (eVec j) k) n (Nat.le_refl n)
    exact intVecEnd_apply T₁ (T₂.toFun (eVec j)) i

end OMA.P_mo_173313

theorem OMA.solution : type_of% @OMA.S_mo_173313.main :=
  ⟨OMA.P_mo_173313.part1_strict_iso,
   OMA.P_mo_173313.part2_monomial_vs_full,
   OMA.P_mo_173313.part3_homotopy_zigzag,
   OMA.P_mo_173313.part4_discrete_witness⟩
