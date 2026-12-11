import OMAStatements.S_mo_431908

/-!
# Proof of Hilbert Scheme of Divisors in Smooth Projective Varieties (mo-431908)

Constructive, zero-`Classical.choice` proof of `OMA.S_mo_431908.main` using only
`import OMAStatements.S_mo_431908`.
-/

namespace OMA.P_mo_431908

open OMA.S_mo_431908

-- ============================================================================
-- Section 1: Finite Sums and Linear Map Algebra over a Field
-- ============================================================================

private theorem finSumK_congr {K : Type} [AddCommMonoid K] {m : Nat} {f g : Fin m → K}
    (h : ∀ i, f i = g i) : finSumK f = finSumK g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem finSumK_const_zero {K : Type} [AddCommMonoid K] (m : Nat) :
    finSumK (K := K) (m := m) (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSumK]
    rw [ih, add_zero]

private theorem finSumK_succ {K : Type} [AddCommMonoid K] {m : Nat} (f : Fin (m + 1) → K) :
    finSumK f = f 0 + finSumK (fun i : Fin m => f i.succ) := rfl

private theorem finSumK_add {K : Type} [AddCommMonoid K] {m : Nat} (f g : Fin m → K) :
    finSumK (fun i => f i + g i) = finSumK f + finSumK g := by
  induction m with
  | zero => simp [finSumK]
  | succ m ih =>
    rw [finSumK_succ, finSumK_succ, finSumK_succ, ih, add_assoc, add_assoc,
      add_left_comm (g 0), ← add_assoc]

private theorem finSumK_mul_left {K : Type} [Field K] {m : Nat} (c : K) (f : Fin m → K) :
    finSumK (fun i => c * f i) = c * finSumK f := by
  induction m with
  | zero => simp [finSumK]
  | succ m ih =>
    dsimp only [finSumK]
    rw [ih, mul_add]

private theorem finSumK_mul_right {K : Type} [Field K] {m : Nat} (f : Fin m → K) (c : K) :
    finSumK (fun i => f i * c) = finSumK f * c := by
  induction m with
  | zero => simp [finSumK]
  | succ m ih =>
    dsimp only [finSumK]
    rw [ih, add_mul]

private theorem finSumK_swap {K : Type} [AddCommMonoid K] {a b : Nat} (f : Fin a → Fin b → K) :
    finSumK (fun i => finSumK (fun j => f i j)) =
    finSumK (fun j => finSumK (fun i => f i j)) := by
  induction a with
  | zero =>
    dsimp only [finSumK]
    symm
    exact (finSumK_congr (fun _ => rfl)).trans (finSumK_const_zero b)
  | succ a ih =>
    dsimp only [finSumK]
    rw [ih, ← finSumK_add]

private theorem finSumK_single {K : Type} [AddCommMonoid K] {m : Nat} (c : Fin m) (v : K) :
    finSumK (fun i : Fin m => if i = c then v else 0) = v := by
  induction m with
  | zero => exact Fin.elim0 c
  | succ m ih =>
    rw [finSumK_succ]
    cases c using Fin.cases with
    | zero =>
      rw [if_pos rfl]
      have hz : finSumK (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then v else 0) = 0 := by
        have h1 : (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then v else 0) = (fun _ => 0) :=
          funext (fun i => if_neg (Fin.succ_ne_zero i))
        rw [h1, finSumK_const_zero]
      rw [hz, add_zero]
    | succ c' =>
      rw [if_neg (Fin.succ_ne_zero c').symm, zero_add]
      have h1 : (fun i : Fin m => if i.succ = c'.succ then v else 0) =
          (fun i : Fin m => if i = c' then v else 0) :=
        funext (fun i => by
          by_cases hi : i = c'
          · subst hi; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg hi, if_neg (fun h => hi (Fin.succ_inj.mp h))])
      rw [h1, ih c']

private def linId (K : Type) [Field K] (m : Nat) : LinMap K m m :=
  fun i j => if i = j then 1 else 0

private theorem linApply_eval {K : Type} [Field K] {m n : Nat} (f : LinMap K m n)
    (v : Fin m → K) (i : Fin n) :
    linApply f v i = finSumK (fun j => f i j * v j) := rfl

private theorem linApply_id {K : Type} [Field K] {m : Nat} (v : Fin m → K) :
    linApply (linId K m) v = v := by
  funext i
  dsimp only [linApply, linId]
  have h : (fun j : Fin m => (if i = j then (1 : K) else 0) * v j) =
      (fun j : Fin m => if j = i then v i else 0) :=
    funext (fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · rw [if_neg hji, if_neg (Ne.symm hji), zero_mul])
  rw [h, finSumK_single]

private theorem linApply_zero {K : Type} [Field K] {m n : Nat} (f : LinMap K m n) :
    linApply f (fun _ => 0) = (fun _ => 0) := by
  funext i
  dsimp only [linApply]
  have h : (fun j : Fin m => f i j * (0 : K)) = (fun _ => 0) := funext (fun _ => mul_zero _)
  rw [h, finSumK_const_zero]

private theorem linApply_add {K : Type} [Field K] {m n : Nat} (f : LinMap K m n)
    (u v : Fin m → K) :
    linApply f (fun j => u j + v j) = fun i => linApply f u i + linApply f v i := by
  funext i
  dsimp only [linApply]
  rw [← finSumK_add]
  exact finSumK_congr (fun j => mul_add _ _ _)

private theorem linApply_smul {K : Type} [Field K] {m n : Nat} (f : LinMap K m n)
    (c : K) (u : Fin m → K) :
    linApply f (fun j => c * u j) = fun i => c * linApply f u i := by
  funext i
  dsimp only [linApply]
  rw [← finSumK_mul_left]
  exact finSumK_congr (fun j => by rw [← mul_assoc, mul_comm (f i j) c, mul_assoc])

private theorem linApply_sub {K : Type} [Field K] {m n : Nat} (f : LinMap K m n)
    (u v : Fin m → K) :
    linApply f (fun j => u j - v j) = fun i => linApply f u i - linApply f v i := by
  have h1 : (fun j => u j - v j) = (fun j => u j + (-1 : K) * v j) :=
    funext (fun j => by rw [neg_one_mul, sub_eq_add_neg])
  rw [h1, linApply_add, linApply_smul]
  funext i
  dsimp only
  rw [neg_one_mul, ← sub_eq_add_neg]

private theorem linApply_comp {K : Type} [Field K] {a b c : Nat}
    (g : LinMap K b c) (f : LinMap K a b) (v : Fin a → K) :
    linApply (linComp g f) v = linApply g (linApply f v) := by
  funext i
  dsimp only [linApply, linComp]
  have h1 : finSumK (fun k => finSumK (fun j => g i j * f j k) * v k) =
      finSumK (fun k => finSumK (fun j => g i j * (f j k * v k))) :=
    finSumK_congr (fun k => by
      rw [← finSumK_mul_right]
      exact finSumK_congr (fun j => mul_assoc _ _ _))
  rw [h1, finSumK_swap]
  exact finSumK_congr (fun j => finSumK_mul_left _ _)

private theorem linMap_ext {K : Type} [Field K] {m n : Nat} {f g : LinMap K m n}
    (h : ∀ v : Fin m → K, linApply f v = linApply g v) : f = g := by
  funext i j
  have hv := congrFun (h (fun k => if k = j then 1 else 0)) i
  dsimp only [linApply] at hv
  have hf : finSumK (fun k => f i k * (if k = j then (1 : K) else 0)) = f i j := by
    have h1 : (fun k => f i k * (if k = j then (1 : K) else 0)) =
        (fun k => if k = j then f i j else 0) :=
      funext (fun k => by
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk])
    rw [h1, finSumK_single]
  have hg : finSumK (fun k => g i k * (if k = j then (1 : K) else 0)) = g i j := by
    have h1 : (fun k => g i k * (if k = j then (1 : K) else 0)) =
        (fun k => if k = j then g i j else 0) :=
      funext (fun k => by
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk])
    rw [h1, finSumK_single]
  rw [hf, hg] at hv
  exact hv

private theorem isInjective_iff_ker_zero {K : Type} [Field K] {m n : Nat} (f : LinMap K m n) :
    IsInjective f ↔ ∀ v : Fin m → K, linApply f v = (fun _ => 0) → v = (fun _ => 0) := by
  constructor
  · intro hinj v hv
    exact hinj v (fun _ => 0) (hv.trans (linApply_zero f).symm)
  · intro hker u v huv
    have hsub : linApply f (fun j => u j - v j) = fun _ => 0 := by
      rw [linApply_sub, huv]
      funext i; exact sub_self _
    have hz := hker (fun j => u j - v j) hsub
    funext j
    have hj := congrFun hz j
    exact sub_eq_zero.mp hj

private theorem isInjective_comp {K : Type} [Field K] {a b c : Nat}
    {g : LinMap K b c} {f : LinMap K a b} (hg : IsInjective g) (hf : IsInjective f) :
    IsInjective (linComp g f) := by
  intro u v huv
  rw [linApply_comp, linApply_comp] at huv
  exact hf u v (hg _ _ huv)

private theorem isInjective_of_leftInv {K : Type} [Field K] {m n : Nat}
    {f : LinMap K m n} {l : LinMap K n m} (h : linComp l f = linId K m) :
    IsInjective f := by
  intro u v huv
  have h1 := congrArg (linApply l) huv
  rw [← linApply_comp, ← linApply_comp, h, linApply_id, linApply_id] at h1
  exact h1

private theorem isSurjective_of_rightInv {K : Type} [Field K] {m n : Nat}
    {f : LinMap K m n} {s : LinMap K n m} (h : linComp f s = linId K n) :
    IsSurjective f := by
  intro w
  refine ⟨linApply s w, ?_⟩
  rw [← linApply_comp, h, linApply_id]

-- ============================================================================
-- Section 2: Constructive Linear Algebra (Steinitz Exchange & Splitting)
-- ============================================================================

/-- Constructive search for a nonzero coordinate in `Fin n → K`. -/
private def findNonzero {K : Type} [Field K] [DecidableEq K] :
    {n : Nat} → (v : Fin n → K) → Option { i : Fin n // v i ≠ 0 }
  | 0, _ => none
  | n + 1, v =>
    if h0 : v ⟨0, Nat.zero_lt_succ n⟩ ≠ 0 then
      some ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
    else
      match findNonzero (fun i : Fin n => v i.succ) with
      | none => none
      | some ⟨i, hi⟩ => some ⟨i.succ, hi⟩

private theorem findNonzero_none {K : Type} [Field K] [DecidableEq K] {n : Nat}
    (v : Fin n → K) (h : findNonzero v = none) : v = fun _ => 0 := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    dsimp only [findNonzero] at h
    by_cases h0 : v ⟨0, Nat.zero_lt_succ n⟩ ≠ 0
    · rw [dif_pos h0] at h; cases h
    · rw [dif_neg h0] at h
      have hv0 : v ⟨0, Nat.zero_lt_succ n⟩ = 0 := Decidable.byContradiction h0
      cases hf : findNonzero (fun i : Fin n => v i.succ) with
      | none =>
        have htail := ih (fun i : Fin n => v i.succ) hf
        funext i
        cases i using Fin.cases with
        | zero => exact hv0
        | succ i' => exact congrFun htail i'
      | some p =>
        rw [hf] at h; cases h

/-- Skip index `p : Fin (n + 1)` when mapping `Fin n → Fin (n + 1)`. -/
private def skipIdx {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.1 < p.1 then ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else i.succ

private theorem skipIdx_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : skipIdx p i ≠ p := by
  dsimp only [skipIdx]
  by_cases h : i.1 < p.1
  · rw [if_pos h]; intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  · rw [if_neg h]; intro heq; have := congrArg Fin.val heq; dsimp only [Fin.val_succ] at this; omega

private theorem skipIdx_surj_ne {n : Nat} (p q : Fin (n + 1)) (hq : q ≠ p) :
    ∃ i : Fin n, skipIdx p i = q := by
  by_cases h : q.1 < p.1
  · refine ⟨⟨q.1, by omega⟩, ?_⟩
    dsimp only [skipIdx]
    rw [if_pos h]
  · have hgt : p.1 < q.1 := by
      have hne : q.1 ≠ p.1 := fun e => hq (Fin.ext e)
      omega
    refine ⟨⟨q.1 - 1, by omega⟩, ?_⟩
    dsimp only [skipIdx]
    rw [if_neg (by omega)]
    apply Fin.ext; simp only [Fin.val_succ]; omega

/-- Constructive Steinitz exchange / pigeonhole: an injective linear map `K^m ↪ K^n` forces `m ≤ n`. -/
private theorem inj_le_dim {K : Type} [Field K] [DecidableEq K] :
    ∀ {m n : Nat} (f : LinMap K m n), IsInjective f → m ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, n, f, hinj => by
    let col0 : Fin n → K := fun i => f i 0
    cases hfind : findNonzero col0 with
    | none =>
      have hcol0 := findNonzero_none col0 hfind
      have he0 : linApply f (fun j : Fin (m + 1) => if j = 0 then 1 else 0) =
          fun _ => 0 := by
        funext i
        dsimp only [linApply]
        have hrew : (fun j : Fin (m + 1) => f i j * (if j = 0 then (1 : K) else 0)) =
            (fun j : Fin (m + 1) => if j = 0 then f i 0 else 0) :=
          funext (fun j => by
            by_cases hj : j = 0
            · subst hj; simp
            · rw [if_neg hj, if_neg hj, mul_zero])
        rw [hrew, finSumK_single]
        exact congrFun hcol0 i
      have hz := (isInjective_iff_ker_zero f).mp hinj _ he0
      have h10 : (1 : K) = 0 := by
        have := congrFun hz 0
        simp at this
      exact absurd h10 one_ne_zero
    | some s =>
      rcases s with ⟨p, hp⟩
      cases n with
      | zero => exact Fin.elim0 p
      | succ n' =>
        let g : LinMap K m n' := fun i' j' =>
          f (skipIdx p i') j'.succ - (f (skipIdx p i') 0 * (f p 0)⁻¹) * f p j'.succ
        have hginj : IsInjective g := by
          rw [isInjective_iff_ker_zero]
          intro u hu
          let x0 : K := -((f p 0)⁻¹ * finSumK (fun j' : Fin m => f p j'.succ * u j'))
          let v : Fin (m + 1) → K := Fin.cases x0 u
          have hfv : linApply f v = fun _ => 0 := by
            funext q
            by_cases hqp : q = p
            · subst hqp
              dsimp only [linApply]
              rw [finSumK_succ]
              dsimp only [v, x0]
              simp only [Fin.cases_zero, Fin.cases_succ]
              have hpne : f q 0 ≠ 0 := hp
              rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hpne, one_mul, neg_add_cancel]
            · obtain ⟨i', hi'⟩ := skipIdx_surj_ne p q hqp
              rw [← hi']
              have hui' := congrFun hu i'
              dsimp only [linApply, g] at hui'
              dsimp only [linApply]
              rw [finSumK_succ]
              dsimp only [v, x0]
              simp only [Fin.cases_zero, Fin.cases_succ]
              have hsum : finSumK (fun j' : Fin m =>
                  (f (skipIdx p i') j'.succ -
                    f (skipIdx p i') 0 * (f p 0)⁻¹ * f p j'.succ) * u j') =
                  finSumK (fun j' : Fin m => f (skipIdx p i') j'.succ * u j') +
                  -(f (skipIdx p i') 0 * (f p 0)⁻¹ *
                    finSumK (fun j' : Fin m => f p j'.succ * u j')) := by
                have hsplit : (fun j' : Fin m =>
                    (f (skipIdx p i') j'.succ -
                      f (skipIdx p i') 0 * (f p 0)⁻¹ * f p j'.succ) * u j') =
                    (fun j' : Fin m => f (skipIdx p i') j'.succ * u j' +
                      (-(f (skipIdx p i') 0 * (f p 0)⁻¹)) * (f p j'.succ * u j')) :=
                  funext (fun j' => by
                    rw [sub_eq_add_neg, add_mul, neg_mul, neg_mul, mul_assoc])
                rw [hsplit, finSumK_add, finSumK_mul_left, neg_mul]
              rw [hsum] at hui'
              rw [mul_neg, ← mul_assoc, add_comm]
              exact hui'
          have hvz := (isInjective_iff_ker_zero f).mp hinj v hfv
          funext j'
          have := congrFun hvz j'.succ
          simpa [v] using this
        exact Nat.succ_le_succ (inj_le_dim g hginj)

/-- Constructive splitting package for a linear map `f : K^m → K^n`. -/
private structure LinSplit {K : Type} [Field K] {m n : Nat} (f : LinMap K m n) where
  r : Nat
  k : Nat
  rk_sum : r + k = m
  p : LinMap K m r
  p_right : LinMap K r m
  p_sec : linComp p p_right = linId K r
  i : LinMap K r n
  i_left : LinMap K n r
  i_ret : linComp i_left i = linId K r
  factor : f = linComp i p
  kerMap : LinMap K k m
  ker_left : LinMap K m k
  ker_ret : linComp ker_left kerMap = linId K k
  exact_ker : ExactAt kerMap f

/-- Master constructive splitting theorem: every linear map `f : K^m → K^n` admits a
full split epi-mono factorization and split kernel over any `[Field K] [DecidableEq K]`. -/
private theorem linApply_split {K : Type} [Field K] {m n : Nat} {f : LinMap K m n}
    (sp : LinSplit f) (v : Fin m → K) :
    linApply f v = linApply sp.i (linApply sp.p v) := by
  rw [← linApply_comp]; exact congrArg (fun g => linApply g v) sp.factor

private def buildLinSplit {K : Type} [Field K] [DecidableEq K] :
    ∀ {m n : Nat} (f : LinMap K m n), LinSplit f
  | 0, n, f =>
    { r := 0
      k := 0
      rk_sum := rfl
      p := linId K 0
      p_right := linId K 0
      p_sec := linMap_ext (fun v => by funext i; exact Fin.elim0 i)
      i := fun _ j => Fin.elim0 j
      i_left := fun j _ => Fin.elim0 j
      i_ret := linMap_ext (fun v => by funext i; exact Fin.elim0 i)
      factor := linMap_ext (fun v => by
        have hv : v = fun _ => 0 := funext (fun j => Fin.elim0 j)
        rw [hv, linApply_zero, linApply_zero])
      kerMap := linId K 0
      ker_left := linId K 0
      ker_ret := linMap_ext (fun v => by funext i; exact Fin.elim0 i)
      exact_ker := fun v => ⟨fun _ => ⟨v, linApply_id v⟩, fun _ => by
        have hv : v = fun _ => 0 := funext (fun j => Fin.elim0 j)
        rw [hv, linApply_zero]⟩ }
  | m + 1, n, f =>
    let f' : LinMap K m n := fun row j' => f row j'.succ
    let sp := buildLinSplit f'
    let v0 : Fin n → K := fun row => f row 0
    let c : Fin sp.r → K := linApply sp.i_left v0
    let w : Fin n → K := fun row => v0 row - linApply sp.i c row
    match hfind : findNonzero w with
    | none =>
      -- Case 1: v0 ∈ im(sp.i), so v0 = sp.i c. Rank stays sp.r, nullity becomes sp.k + 1.
      let u0 : Fin m → K := linApply sp.p_right c
      let pNew : LinMap K (m + 1) sp.r := fun a => Fin.cases (c a) (fun j' => sp.p a j')
      let pRightNew : LinMap K sp.r (m + 1) := Fin.cases (fun _ => 0) sp.p_right
      let kerNew : LinMap K (sp.k + 1) (m + 1) :=
        Fin.cases (Fin.cases 1 (fun _ => 0))
          (fun j' => Fin.cases (-(u0 j')) (fun t => sp.kerMap j' t))
      let kerLeftNew : LinMap K (m + 1) (sp.k + 1) :=
        Fin.cases (Fin.cases 1 (fun _ => 0))
          (fun t => Fin.cases (linApply sp.ker_left u0 t) (fun j' => sp.ker_left t j'))
      { r := sp.r
        k := sp.k + 1
        rk_sum := by have := sp.rk_sum; omega
        p := pNew
        p_right := pRightNew
        p_sec := linMap_ext (fun y => by
          rw [linApply_comp, linApply_id]
          have hp : linApply pNew (linApply pRightNew y) = linApply sp.p (linApply sp.p_right y) := by
            funext a
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [pNew, pRightNew]
            simp only [Fin.cases_zero, Fin.cases_succ]
            have hz : finSumK (fun j : Fin sp.r => (0 : K) * y j) = 0 := by
              rw [finSumK_congr (fun _ => zero_mul _), finSumK_const_zero]
            rw [hz, mul_zero, zero_add]
          rw [hp, ← linApply_comp, sp.p_sec, linApply_id])
        i := sp.i
        i_left := sp.i_left
        i_ret := sp.i_ret
        factor := linMap_ext (fun v => by
          rw [linApply_comp]
          have hw0 : w = fun _ => 0 := findNonzero_none w hfind
          have hv0eq : v0 = linApply sp.i c := funext (fun row => sub_eq_zero.mp (congrFun hw0 row))
          have hpv : linApply pNew v = fun a => v 0 * c a + linApply sp.p (fun j' => v j'.succ) a := by
            funext a
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [pNew]
            simp only [Fin.cases_zero, Fin.cases_succ, mul_comm (c a)]
          rw [hpv, linApply_add, linApply_smul, ← hv0eq, ← linApply_comp, ← sp.factor]
          funext row
          dsimp only [linApply]; rw [finSumK_succ]; dsimp only [f', v0]
          rw [mul_comm (v 0) (f row 0)])
        kerMap := kerNew
        ker_left := kerLeftNew
        ker_ret := linMap_ext (fun y => by
          rw [linApply_comp, linApply_id]
          have h0 : linApply kerNew y 0 = y 0 := by
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [kerNew]
            simp only [Fin.cases_zero, Fin.cases_succ, one_mul]
            rw [finSumK_congr (fun _ => zero_mul _), finSumK_const_zero, add_zero]
          have htail : (fun j' : Fin m => linApply kerNew y j'.succ) =
              fun j' => -(y 0 * u0 j') + linApply sp.kerMap (fun t => y t.succ) j' := by
            funext j'
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [kerNew]
            simp only [Fin.cases_zero, Fin.cases_succ, neg_mul, mul_comm (u0 j')]
          funext idx
          cases idx using Fin.cases with
          | zero =>
            rw [linApply_eval, finSumK_succ]
            dsimp only [kerLeftNew]
            simp only [Fin.cases_zero, Fin.cases_succ, one_mul]
            rw [h0, finSumK_congr (fun _ => zero_mul _), finSumK_const_zero, add_zero]
          | succ t =>
            rw [linApply_eval, finSumK_succ]
            dsimp only [kerLeftNew]
            simp only [Fin.cases_zero, Fin.cases_succ]
            rw [h0]
            have hsum : finSumK (fun j' : Fin m => sp.ker_left t j' * linApply kerNew y j'.succ) =
                linApply sp.ker_left (fun j' => -(y 0 * u0 j') + linApply sp.kerMap (fun s => y s.succ) j') t := by
              rw [← htail]; rfl
            rw [hsum, linApply_add]
            have hneg : linApply sp.ker_left (fun j' => -(y 0 * u0 j')) t =
                -(y 0 * linApply sp.ker_left u0 t) := by
              have h1 : (fun j' => -(y 0 * u0 j')) =
                  (fun j' => (-y 0) * u0 j') := funext (fun _ => (neg_mul _ _).symm)
              rw [h1, linApply_smul]; dsimp only; rw [neg_mul]
            dsimp only
            rw [hneg, ← linApply_comp sp.ker_left sp.kerMap, sp.ker_ret, linApply_id, mul_comm (linApply sp.ker_left u0 t),
              ← add_assoc, add_neg_cancel, zero_add])
        exact_ker := fun v => by
          have hw0 : w = fun _ => 0 := findNonzero_none w hfind
          have hv0eq : v0 = linApply sp.i c := funext (fun row => sub_eq_zero.mp (congrFun hw0 row))
          have hfu0 : linApply f' u0 = v0 := by
            dsimp only [u0]
            rw [linApply_split sp, ← linApply_comp sp.p sp.p_right, sp.p_sec, linApply_id, ← hv0eq]
          have hfv_eq : linApply f v = linApply f' (fun j' => v j'.succ + v 0 * u0 j') := by
            rw [linApply_add, linApply_smul, hfu0]
            funext row
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [f', v0]
            rw [add_comm, mul_comm (v 0)]
          constructor
          · intro hfv
            rw [hfv_eq] at hfv
            obtain ⟨y', hy'⟩ := (sp.exact_ker _).mp hfv
            refine ⟨Fin.cases (v 0) y', ?_⟩
            funext j
            cases j using Fin.cases with
            | zero =>
              dsimp only [linApply]; rw [finSumK_succ]; dsimp only [kerNew]
              simp only [Fin.cases_zero, Fin.cases_succ, one_mul]
              rw [finSumK_congr (fun _ => zero_mul _), finSumK_const_zero, add_zero]
            | succ j' =>
              dsimp only [linApply]; rw [finSumK_succ]; dsimp only [kerNew]
              simp only [Fin.cases_zero, Fin.cases_succ]
              have hyj := congrFun hy' j'
              dsimp only [linApply] at hyj
              rw [hyj, neg_mul, mul_comm (u0 j'), add_comm (v j'.succ), ← add_assoc, neg_add_cancel, zero_add]
          · rintro ⟨y, rfl⟩
            rw [hfv_eq]
            apply (sp.exact_ker _).mpr
            refine ⟨fun t => y t.succ, ?_⟩
            funext j'
            have h0 : linApply kerNew y 0 = y 0 := by
              dsimp only [linApply]; rw [finSumK_succ]; dsimp only [kerNew]
              simp only [Fin.cases_zero, Fin.cases_succ, one_mul]
              rw [finSumK_congr (fun _ => zero_mul _), finSumK_const_zero, add_zero]
            rw [h0]
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [kerNew]
            simp only [Fin.cases_zero, Fin.cases_succ, neg_mul, mul_comm (u0 j')]
            rw [add_comm (-(y 0 * u0 j')), add_assoc, neg_add_cancel, add_zero] }
    | some ⟨q, hq⟩ =>
      -- Case 2: w q ≠ 0, so v0 ∉ im(sp.i). Rank becomes sp.r + 1, nullity stays sp.k.
      let pNew : LinMap K (m + 1) (sp.r + 1) :=
        Fin.cases (Fin.cases 1 (fun _ => 0)) (fun a => Fin.cases 0 (fun j' => sp.p a j'))
      let pRightNew : LinMap K (sp.r + 1) (m + 1) :=
        Fin.cases (Fin.cases 1 (fun _ => 0)) (fun j' => Fin.cases 0 (fun a => sp.p_right j' a))
      let iNew : LinMap K (sp.r + 1) n := fun row => Fin.cases (v0 row) (fun a => sp.i row a)
      -- Row functional l0(z) = (w q)⁻¹ * (z q - (sp.i (sp.i_left z)) q)
      let l0Row : Fin n → K := fun col =>
        (w q)⁻¹ * ((if q = col then (1 : K) else 0) - finSumK (fun a : Fin sp.r => sp.i q a * sp.i_left a col))
      let iLeftNew : LinMap K n (sp.r + 1) :=
        Fin.cases l0Row (fun a col => sp.i_left a col - c a * l0Row col)
      let kerNew : LinMap K sp.k (m + 1) := Fin.cases (fun _ => 0) sp.kerMap
      let kerLeftNew : LinMap K (m + 1) sp.k := fun t => Fin.cases 0 (fun j' => sp.ker_left t j')
      have hl0_eval : ∀ z : Fin n → K,
          finSumK (fun col : Fin n => l0Row col * z col) = (w q)⁻¹ * (z q - linApply sp.i (linApply sp.i_left z) q) := by
        intro z
        dsimp only [l0Row]
        have h1 : (fun col : Fin n => (w q)⁻¹ * ((if q = col then (1 : K) else 0) -
            finSumK (fun a : Fin sp.r => sp.i q a * sp.i_left a col)) * z col) =
            (fun col : Fin n => (w q)⁻¹ * ((if col = q then z q else 0) +
              (-1 : K) * finSumK (fun a : Fin sp.r => sp.i q a * (sp.i_left a col * z col)))) :=
          funext (fun col => by
            rw [mul_assoc]
            congr 1
            rw [sub_eq_add_neg, add_mul]
            congr 1
            · by_cases hcq : col = q
              · subst hcq; simp
              · rw [if_neg hcq, if_neg (Ne.symm hcq), zero_mul]
            · rw [neg_mul, ← neg_one_mul, ← finSumK_mul_right]
              congr 1
              exact finSumK_congr (fun a => mul_assoc _ _ _))
        rw [h1, finSumK_mul_left, finSumK_add, finSumK_single, finSumK_mul_left, finSumK_swap]
        congr 1
        rw [neg_one_mul, ← sub_eq_add_neg]
        congr 1
        dsimp only [linApply]
        exact finSumK_congr (fun a => finSumK_mul_left _ _)
      have hi_ret_new : linComp iLeftNew iNew = linId K (sp.r + 1) :=
        linMap_ext (fun y => by
          rw [linApply_comp, linApply_id]
          have hiy : linApply iNew y = fun row => y 0 * v0 row + linApply sp.i (fun a => y a.succ) row := by
            funext row
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [iNew]
            simp only [Fin.cases_zero, Fin.cases_succ, mul_comm (v0 row)]
          have hil_iy : linApply sp.i_left (linApply iNew y) =
              fun a => y 0 * c a + y a.succ := by
            rw [hiy, linApply_add, linApply_smul, ← linApply_comp, sp.i_ret, linApply_id]
          have hl0_iy : finSumK (fun col : Fin n => l0Row col * linApply iNew y col) = y 0 := by
            rw [hl0_eval, hil_iy, linApply_add, linApply_smul]
            have hqeq : linApply iNew y q - (y 0 * linApply sp.i c q +
                linApply sp.i (fun a => y a.succ) q) = y 0 * w q := by
              rw [hiy]
              dsimp only [w]
              rw [mul_sub, add_sub_add_right_eq_sub]
            rw [hqeq, mul_comm (y 0) (w q), ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
          funext idx
          cases idx using Fin.cases with
          | zero =>
            dsimp only [linApply, iLeftNew]
            simp only [Fin.cases_zero]
            exact hl0_iy
          | succ a =>
            rw [linApply_eval]
            dsimp only [iLeftNew]
            simp only [Fin.cases_succ]
            have hsplit : (fun col : Fin n => (sp.i_left a col - c a * l0Row col) * linApply iNew y col) =
                (fun col : Fin n => sp.i_left a col * linApply iNew y col +
                  (-c a) * (l0Row col * linApply iNew y col)) :=
              funext (fun col => by rw [sub_eq_add_neg, add_mul, neg_mul, neg_mul, mul_assoc])
            rw [hsplit, finSumK_add, finSumK_mul_left, hl0_iy]
            have hleft := congrFun hil_iy a
            rw [linApply_eval] at hleft
            rw [hleft, neg_mul, mul_comm (c a), add_comm (y 0 * c a),
              add_assoc, add_neg_cancel, add_zero])
      { r := sp.r + 1
        k := sp.k
        rk_sum := by have := sp.rk_sum; omega
        p := pNew
        p_right := pRightNew
        p_sec := linMap_ext (fun y => by
          rw [linApply_comp, linApply_id]
          have h0 : linApply pRightNew y 0 = y 0 := by
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [pRightNew]
            simp only [Fin.cases_zero, Fin.cases_succ, one_mul]
            rw [finSumK_congr (fun _ => zero_mul _), finSumK_const_zero, add_zero]
          have htail : (fun j' : Fin m => linApply pRightNew y j'.succ) = linApply sp.p_right (fun a => y a.succ) := by
            funext j'
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [pRightNew]
            simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          funext idx
          cases idx using Fin.cases with
          | zero =>
            rw [linApply_eval, finSumK_succ]
            dsimp only [pNew]
            simp only [Fin.cases_zero, Fin.cases_succ, one_mul]
            rw [h0, finSumK_congr (fun _ => zero_mul _), finSumK_const_zero, add_zero]
          | succ a =>
            rw [linApply_eval, finSumK_succ]
            dsimp only [pNew]
            simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
            have := congrFun (by rw [← linApply_comp, sp.p_sec, linApply_id] :
              linApply sp.p (linApply sp.p_right (fun b => y b.succ)) = fun b => y b.succ) a
            rw [← htail] at this
            exact this)
        i := iNew
        i_left := iLeftNew
        i_ret := hi_ret_new
        factor := linMap_ext (fun v => by
          rw [linApply_comp]
          have hp0 : linApply pNew v 0 = v 0 := by
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [pNew]
            simp only [Fin.cases_zero, Fin.cases_succ, one_mul]
            rw [finSumK_congr (fun _ => zero_mul _), finSumK_const_zero, add_zero]
          have hptail : (fun a : Fin sp.r => linApply pNew v a.succ) = linApply sp.p (fun j' => v j'.succ) := by
            funext a
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [pNew]
            simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          funext row
          symm
          rw [linApply_eval, finSumK_succ]
          dsimp only [iNew]
          simp only [Fin.cases_zero, Fin.cases_succ]
          rw [hp0]
          have h2 : finSumK (fun a : Fin sp.r => sp.i row a * linApply pNew v a.succ) =
              linApply f' (fun j' => v j'.succ) row := by
            have := congrFun (linApply_split sp (fun j' => v j'.succ)) row
            rw [← hptail] at this
            exact this.symm
          rw [h2]; rfl)
        kerMap := kerNew
        ker_left := kerLeftNew
        ker_ret := linMap_ext (fun y => by
          rw [linApply_comp, linApply_id]
          funext t
          dsimp only [linApply]; rw [finSumK_succ]; dsimp only [kerLeftNew, kerNew]
          simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          exact congrFun (by rw [← linApply_comp, sp.ker_ret, linApply_id] :
            linApply sp.ker_left (linApply sp.kerMap y) = y) t)
        exact_ker := fun v => by
          have hi_inj : IsInjective iNew := isInjective_of_leftInv hi_ret_new
          have hp0 : linApply pNew v 0 = v 0 := by
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [pNew]
            simp only [Fin.cases_zero, Fin.cases_succ, one_mul]
            rw [finSumK_congr (fun _ => zero_mul _), finSumK_const_zero, add_zero]
          have hptail : (fun a : Fin sp.r => linApply pNew v a.succ) = linApply sp.p (fun j' => v j'.succ) := by
            funext a
            dsimp only [linApply]; rw [finSumK_succ]; dsimp only [pNew]
            simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          have hfact : linApply f v = linApply iNew (linApply pNew v) := by
            funext row
            symm
            rw [linApply_eval, finSumK_succ]
            dsimp only [iNew]
            simp only [Fin.cases_zero, Fin.cases_succ]
            rw [hp0]
            have h2 : finSumK (fun a : Fin sp.r => sp.i row a * linApply pNew v a.succ) =
                linApply f' (fun j' => v j'.succ) row := by
              have := congrFun (linApply_split sp (fun j' => v j'.succ)) row
              rw [← hptail] at this
              exact this.symm
            rw [h2]; rfl
          constructor
          · intro hfv
            rw [hfact] at hfv
            have hpv0 : linApply pNew v = fun _ => 0 := (isInjective_iff_ker_zero iNew).mp hi_inj _ hfv
            have hv0 : v 0 = 0 := by
              have := congrFun hpv0 0
              rwa [hp0] at this
            have hfv' : linApply f' (fun j' => v j'.succ) = fun _ => 0 := by
              rw [sp.factor, linApply_comp]
              have htail0 : linApply sp.p (fun j' => v j'.succ) = fun _ => 0 := by
                funext a
                have := congrFun hpv0 a.succ
                rw [← congrFun hptail a]
                exact this
              rw [htail0, linApply_zero]
            obtain ⟨y, hy⟩ := (sp.exact_ker _).mp hfv'
            refine ⟨y, ?_⟩
            funext j
            cases j using Fin.cases with
            | zero =>
              dsimp only [linApply, kerNew]
              simp only [Fin.cases_zero]
              rw [finSumK_congr (fun _ => zero_mul _), finSumK_const_zero, hv0]
            | succ j' =>
              dsimp only [linApply, kerNew]
              simp only [Fin.cases_succ]
              exact congrFun hy j'
          · rintro ⟨y, rfl⟩
            rw [hfact]
            have hp0' : linApply pNew (linApply kerNew y) = fun _ => 0 := by
              funext idx
              cases idx using Fin.cases with
              | zero =>
                rw [linApply_eval, finSumK_succ]
                dsimp only [pNew]
                simp only [Fin.cases_zero, Fin.cases_succ, one_mul]
                have hker0' : linApply kerNew y 0 = 0 := by
                  rw [linApply_eval]; dsimp only [kerNew]; simp only [Fin.cases_zero]
                  rw [finSumK_congr (fun _ => zero_mul _), finSumK_const_zero]
                rw [hker0', finSumK_congr (fun _ => zero_mul _), finSumK_const_zero, add_zero]
              | succ a =>
                dsimp only [linApply]; rw [finSumK_succ]; dsimp only [pNew, kerNew]
                simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
                have hker0 := (sp.exact_ker (linApply sp.kerMap y)).mpr ⟨y, rfl⟩
                rw [linApply_split sp] at hker0
                have hpz := (isInjective_iff_ker_zero sp.i).mp (isInjective_of_leftInv sp.i_ret) _ hker0
                exact congrFun hpz a
            rw [hp0', linApply_zero] }

-- ============================================================================
-- Section 3: Rank Uniqueness, Exact-Sequence Rank-Nullity & Divisor LES
-- ============================================================================

private theorem hasRank_of_split {K : Type} [Field K] {m n : Nat} {f : LinMap K m n}
    (sp : LinSplit f) : HasRank f sp.r :=
  ⟨sp.p, sp.i, isSurjective_of_rightInv sp.p_sec, isInjective_of_leftInv sp.i_ret, sp.factor⟩

private theorem hasRank_eq {K : Type} [Field K] {m n r1 r2 : Nat} {f : LinMap K m n}
    (h : HasRank f r1) (heq : r1 = r2) : HasRank f r2 := by
  subst heq; exact h

private theorem hasRank_unique {K : Type} [Field K] [DecidableEq K] {m n r1 r2 : Nat}
    {f : LinMap K m n} (h1 : HasRank f r1) (h2 : HasRank f r2) : r1 = r2 := by
  have hle : ∀ {a b : Nat}, HasRank f a → HasRank f b → a ≤ b := by
    intro a b ⟨p1, i1, hp1, hi1, hf1⟩ ⟨p2, i2, _, hi2, hf2⟩
    let sp1 := buildLinSplit p1
    have hsp1_r : sp1.r = a := by
      have h1' : sp1.r ≤ a := inj_le_dim sp1.i (isInjective_of_leftInv sp1.i_ret)
      have h2' : a ≤ sp1.r := by
        -- sp1.i is surjective because p1 = sp1.i ∘ sp1.p is surjective!
        have hi_surj : IsSurjective sp1.i := fun w => by
          obtain ⟨u, hu⟩ := hp1 w
          refine ⟨linApply sp1.p u, ?_⟩
          rw [← linApply_comp, ← sp1.factor, hu]
        have hcomp_inj : IsInjective sp1.i_left := by
          intro x y hxy
          obtain ⟨u, hu⟩ := hi_surj x
          obtain ⟨v, hv⟩ := hi_surj y
          rw [← hu, ← hv, ← linApply_comp, ← linApply_comp, sp1.i_ret, linApply_id, linApply_id] at hxy
          rw [← hu, ← hv, hxy]
        exact inj_le_dim sp1.i_left hcomp_inj
      omega
    -- Using sp1.p_right and sp1.i_left: p1 ∘ (sp1.p_right ∘ sp1.i_left) = id_a
    have hsec : linComp p1 (linComp sp1.p_right sp1.i_left) = linId K a := by
      have hi_surj : IsSurjective sp1.i := fun w => by
        obtain ⟨u, hu⟩ := hp1 w
        refine ⟨linApply sp1.p u, ?_⟩
        rw [← linApply_comp, ← sp1.factor, hu]
      have hi_sec : linComp sp1.i sp1.i_left = linId K a := linMap_ext (fun w => by
        rw [linApply_comp, linApply_id]
        obtain ⟨u, rfl⟩ := hi_surj w
        rw [← linApply_comp sp1.i_left sp1.i, sp1.i_ret, linApply_id])
      exact linMap_ext (fun w => by
        rw [linApply_comp, linApply_comp, linApply_id, linApply_split sp1,
          ← linApply_comp sp1.p sp1.p_right, sp1.p_sec, linApply_id, ← linApply_comp, hi_sec, linApply_id])
    let s1 : LinMap K a m := linComp sp1.p_right sp1.i_left
    have hcomp_eq : linComp i2 (linComp p2 s1) = i1 := linMap_ext (fun w => by
      rw [linApply_comp, linApply_comp, ← linApply_comp i2 p2, ← hf2, hf1, linApply_comp,
        ← linApply_comp p1 s1, hsec, linApply_id])
    have hinj : IsInjective (linComp p2 s1) := by
      intro u v huv
      have h1' := congrArg (linApply i2) huv
      rw [← linApply_comp, ← linApply_comp, hcomp_eq] at h1'
      exact hi1 u v h1'
    exact inj_le_dim (linComp p2 s1) hinj
  exact Nat.le_antisymm (hle h1 h2) (hle h2 h1)

private theorem hasRank_le_codom {K : Type} [Field K] [DecidableEq K] {m n r : Nat}
    {f : LinMap K m n} (hr : HasRank f r) : r ≤ n := by
  obtain ⟨_, i, _, hi, _⟩ := hr
  exact inj_le_dim i hi

private theorem hasRank_of_injective {K : Type} [Field K] {m n : Nat}
    {f : LinMap K m n} (hf : IsInjective f) : HasRank f m :=
  ⟨linId K m, f, isSurjective_of_rightInv (linMap_ext (fun v => by rw [linApply_comp, linApply_id, linApply_id])),
    hf, linMap_ext (fun v => by rw [linApply_comp, linApply_id])⟩

private theorem isInjective_of_hasRank_dom {K : Type} [Field K] [DecidableEq K] {m n : Nat}
    {f : LinMap K m n} (hr : HasRank f m) : IsInjective f := by
  let sp := buildLinSplit f
  have hrm : sp.r = m := hasRank_unique (hasRank_of_split sp) hr
  have hk0 : sp.k = 0 := by have := sp.rk_sum; omega
  rw [isInjective_iff_ker_zero]
  intro v hv
  obtain ⟨y, hy⟩ := (sp.exact_ker v).mp hv
  rw [← hy]
  have hy0 : y = fun _ => 0 := funext (fun j => by have : j.1 < 0 := hk0 ▸ j.2; omega)
  rw [hy0, linApply_zero]

private theorem isSurjective_iff_hasRank_codom {K : Type} [Field K] [DecidableEq K] {m n : Nat}
    (f : LinMap K m n) : IsSurjective f ↔ HasRank f n := by
  constructor
  · intro hf
    exact ⟨f, linId K n, hf, isInjective_of_leftInv (linMap_ext (fun v => by rw [linApply_comp, linApply_id, linApply_id])),
      linMap_ext (fun v => by rw [linApply_comp, linApply_id])⟩
  · intro hr
    let sp := buildLinSplit f
    have hrn : sp.r = n := hasRank_unique (hasRank_of_split sp) hr
    -- sp.i : K^{sp.r} → K^n is injective with sp.r = n, so it is surjective!
    -- Apply buildLinSplit to sp.i_left : K^n → K^{sp.r}: sp.i_left is surjective (right inverse sp.i),
    -- so its rank is sp.r = n, hence its nullity is 0, hence sp.i_left is injective!
    have hsurj_left : IsSurjective sp.i_left := isSurjective_of_rightInv sp.i_ret
    have hrank_left : HasRank sp.i_left sp.r :=
      ⟨sp.i_left, linId K sp.r, hsurj_left,
        isInjective_of_leftInv (linMap_ext (fun v => by rw [linApply_comp, linApply_id, linApply_id])),
        linMap_ext (fun v => by rw [linApply_comp, linApply_id])⟩
    have hinj_left : IsInjective sp.i_left := isInjective_of_hasRank_dom (hasRank_eq hrank_left hrn)
    intro w
    refine ⟨linApply sp.p_right (linApply sp.i_left w), ?_⟩
    rw [linApply_split sp, ← linApply_comp sp.p sp.p_right, sp.p_sec, linApply_id]
    apply hinj_left
    rw [← linApply_comp, sp.i_ret, linApply_id]

private theorem exactAt_rank_sum {K : Type} [Field K] [DecidableEq K] {a b c r1 r2 : Nat}
    {f : LinMap K a b} {g : LinMap K b c}
    (hex : ExactAt f g) (h1 : HasRank f r1) (h2 : HasRank g r2) : r1 + r2 = b := by
  let spg := buildLinSplit g
  have hr2 : spg.r = r2 := hasRank_unique (hasRank_of_split spg) h2
  let spf := buildLinSplit f
  have hr1 : spf.r = r1 := hasRank_unique (hasRank_of_split spf) h1
  -- Show spf.r = spg.k via mutual injections spg.ker_left ∘ spf.i and spf.i_left ∘ spg.kerMap
  have hle1 : spf.r ≤ spg.k := by
    have hinj : IsInjective (linComp spg.ker_left spf.i) := by
      rw [isInjective_iff_ker_zero]
      intro u hu
      have hfu : ∃ x, linApply f x = linApply spf.i u := by
        refine ⟨linApply spf.p_right u, ?_⟩
        rw [linApply_split spf, ← linApply_comp spf.p spf.p_right, spf.p_sec, linApply_id]
      have hg0 : linApply g (linApply spf.i u) = fun _ => 0 := (hex _).mpr hfu
      obtain ⟨y, hy⟩ := (spg.exact_ker _).mp hg0
      rw [linApply_comp, ← hy, ← linApply_comp, spg.ker_ret, linApply_id] at hu
      rw [hu, linApply_zero] at hy
      exact (isInjective_iff_ker_zero spf.i).mp (isInjective_of_leftInv spf.i_ret) u hy.symm
    exact inj_le_dim (linComp spg.ker_left spf.i) hinj
  have hle2 : spg.k ≤ spf.r := by
    have hinj : IsInjective (linComp spf.i_left spg.kerMap) := by
      rw [isInjective_iff_ker_zero]
      intro y hy
      have hg0 : linApply g (linApply spg.kerMap y) = fun _ => 0 := (spg.exact_ker _).mpr ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := (hex _).mp hg0
      rw [spf.factor, linApply_comp] at hx
      rw [linApply_comp, ← hx, ← linApply_comp, spf.i_ret, linApply_id] at hy
      rw [hy, linApply_zero] at hx
      exact (isInjective_iff_ker_zero spg.kerMap).mp (isInjective_of_leftInv spg.ker_ret) y hx.symm
    exact inj_le_dim (linComp spf.i_left spg.kerMap) hinj
  have heq : spf.r = spg.k := Nat.le_antisymm hle1 hle2
  have hsum := spg.rk_sum
  omega

private theorem part1_divisor_les (K : Type) [Field K] [DecidableEq K]
    (les : DivisorCohomologyLES K) :
    les.h0O ≤ les.h0L ∧
    (∃ k : Nat, k ≤ les.h1O ∧
      HasRank les.alpha (les.h1O - k) ∧
      les.h0LD = (les.h0L - les.h0O) + k ∧
      (k = 0 ↔ IsSurjective les.res) ∧
      (k = 0 ↔ IsInjective les.alpha)) ∧
    (les.h1L < les.h1O → les.h0L - les.h0O < les.h0LD ∧ ¬ IsSurjective les.res) ∧
    (les.h1O = 0 → les.h0LD = les.h0L - les.h0O ∧ IsSurjective les.res) := by
  have hiota : HasRank les.iota les.h0O := hasRank_of_injective les.iota_inj
  let spRes := buildLinSplit les.res
  let spDelta := buildLinSplit les.delta
  let spAlpha := buildLinSplit les.alpha
  have hsum1 : les.h0O + spRes.r = les.h0L :=
    exactAt_rank_sum les.exact_h0L hiota (hasRank_of_split spRes)
  have hsum2 : spRes.r + spDelta.r = les.h0LD :=
    exactAt_rank_sum les.exact_h0LD (hasRank_of_split spRes) (hasRank_of_split spDelta)
  have hsum3 : spDelta.r + spAlpha.r = les.h1O :=
    exactAt_rank_sum les.exact_h1O (hasRank_of_split spDelta) (hasRank_of_split spAlpha)
  have hle_O : les.h0O ≤ les.h0L := by omega
  have hk_le : spDelta.r ≤ les.h1O := by omega
  have hralpha_eq : spAlpha.r = les.h1O - spDelta.r := by omega
  have hralpha : HasRank les.alpha (les.h1O - spDelta.r) := hasRank_eq (hasRank_of_split spAlpha) hralpha_eq
  have h0LD_eq : les.h0LD = (les.h0L - les.h0O) + spDelta.r := by omega
  have hsurj_iff : spDelta.r = 0 ↔ IsSurjective les.res := by
    rw [isSurjective_iff_hasRank_codom]
    constructor
    · intro hk0
      exact hasRank_eq (hasRank_of_split spRes) (by omega)
    · intro hr
      have := hasRank_unique (hasRank_of_split spRes) hr
      omega
  have hinj_iff : spDelta.r = 0 ↔ IsInjective les.alpha := by
    constructor
    · intro hk0
      exact isInjective_of_hasRank_dom (hasRank_eq (hasRank_of_split spAlpha) (by omega))
    · intro hinj
      have := hasRank_unique (hasRank_of_split spAlpha) (hasRank_of_injective hinj)
      omega
  refine ⟨hle_O, ⟨spDelta.r, hk_le, hralpha, h0LD_eq, hsurj_iff, hinj_iff⟩, ?_, ?_⟩
  · intro hlt
    have hcod : spAlpha.r ≤ les.h1L := hasRank_le_codom (hasRank_of_split spAlpha)
    have hkpos : 0 < spDelta.r := by omega
    refine ⟨by omega, fun hsurj => by
      have := hsurj_iff.mpr hsurj; omega⟩
  · intro h0
    have hk0 : spDelta.r = 0 := by omega
    exact ⟨by omega, hsurj_iff.mp hk0⟩

-- ============================================================================
-- Section 4: Counterexample A — Characteristic-2 Enriques Surface over F_2
-- ============================================================================

private theorem part2_enriques_F2 :
    (1 : F2) + 1 = 0 ∧
    ∀ m : Nat, 1 ≤ m →
      ∃ les : DivisorCohomologyLES F2,
        les.h0O = 1 ∧ les.h0L = m + 1 ∧ les.h1O = 1 ∧ les.h1L = 0 ∧
        les.h0LD = m + 1 ∧ les.h0L - les.h0O < les.h0LD ∧ ¬ IsSurjective les.res := by
  refine ⟨rfl, fun m _ => ?_⟩
  -- Explicit exact sequence:
  -- 0 → F2^1 --ι--> F2^{m+1} --r--> F2^{m+1} --δ--> F2^1 --α--> F2^0
  -- ι(x) = (x, 0, ..., 0)
  -- r(x0, x1, ..., xm) = (x1, ..., xm, 0)
  -- δ(y0, ..., y_{m-1}, ym) = (ym)
  -- α(z) = ()
  let iotaM : LinMap F2 1 (m + 1) := fun i _ => if i.1 = 0 then 1 else 0
  let resM : LinMap F2 (m + 1) (m + 1) := fun i j => if i.1 + 1 = j.1 then 1 else 0
  let deltaM : LinMap F2 (m + 1) 1 := fun _ j => if j.1 = m then 1 else 0
  let alphaM : LinMap F2 1 0 := fun i _ => Fin.elim0 i
  have hiota_eval : ∀ u : Fin 1 → F2, linApply iotaM u = fun i => if i.1 = 0 then u ⟨0, by decide⟩ else 0 := by
    intro u; funext i
    rw [linApply_eval, finSumK_succ]
    dsimp only [iotaM, finSumK]
    by_cases h0 : i.1 = 0
    · rw [if_pos h0, if_pos h0, one_mul, add_zero]; rfl
    · rw [if_neg h0, if_neg h0, zero_mul, add_zero]
  have hres_eval : ∀ v : Fin (m + 1) → F2, linApply resM v = fun i =>
      if h : i.1 < m then v ⟨i.1 + 1, by omega⟩ else 0 := by
    intro v; funext i
    dsimp only [linApply, resM]
    by_cases hi : i.1 < m
    · rw [dif_pos hi]
      have h1 : (fun j : Fin (m + 1) => (if i.1 + 1 = j.1 then (1 : F2) else 0) * v j) =
          (fun j : Fin (m + 1) => if j = ⟨i.1 + 1, by omega⟩ then v ⟨i.1 + 1, by omega⟩ else 0) :=
        funext (fun j => by
          by_cases hj : j = ⟨i.1 + 1, by omega⟩
          · subst hj; simp
          · have hne : i.1 + 1 ≠ j.1 := fun e => hj (Fin.ext e.symm)
            rw [if_neg hj, if_neg hne, zero_mul])
      rw [h1, finSumK_single]
    · rw [dif_neg hi]
      have h1 : (fun j : Fin (m + 1) => (if i.1 + 1 = j.1 then (1 : F2) else 0) * v j) = fun _ => 0 :=
        funext (fun j => by
          have hne : i.1 + 1 ≠ j.1 := by omega
          rw [if_neg hne, zero_mul])
      rw [h1, finSumK_const_zero]
  have hdelta_eval : ∀ w : Fin (m + 1) → F2, linApply deltaM w = fun _ => w ⟨m, Nat.lt_succ_self m⟩ := by
    intro w; funext i
    dsimp only [linApply, deltaM]
    have h1 : (fun j : Fin (m + 1) => (if j.1 = m then (1 : F2) else 0) * w j) =
        (fun j : Fin (m + 1) => if j = ⟨m, Nat.lt_succ_self m⟩ then w ⟨m, Nat.lt_succ_self m⟩ else 0) :=
      funext (fun j => by
        by_cases hj : j = ⟨m, Nat.lt_succ_self m⟩
        · subst hj; simp
        · have hne : j.1 ≠ m := fun e => hj (Fin.ext e)
          rw [if_neg hj, if_neg hne, zero_mul])
    rw [h1, finSumK_single]
  let les : DivisorCohomologyLES F2 :=
    { h0O := 1
      h0L := m + 1
      h0LD := m + 1
      h1O := 1
      h1L := 0
      iota := iotaM
      res := resM
      delta := deltaM
      alpha := alphaM
      iota_inj := fun u v huv => by
        rw [hiota_eval, hiota_eval] at huv
        funext j
        have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by omega)
        subst hj0
        have := congrFun huv 0
        simpa using this
      exact_h0L := fun v => by
        rw [hres_eval]
        constructor
        · intro hv
          refine ⟨fun _ => v 0, ?_⟩
          rw [hiota_eval]
          funext i
          by_cases h0 : i.1 = 0
          · rw [if_pos h0]; exact congrArg v (Fin.ext h0.symm)
          · rw [if_neg h0]
            have hlt : i.1 - 1 < m := by omega
            have hstep := congrFun hv ⟨i.1 - 1, by omega⟩
            rw [dif_pos hlt] at hstep
            have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
            rw [heq] at hstep
            exact hstep.symm
        · rintro ⟨u, rfl⟩
          rw [hiota_eval]
          funext i
          by_cases hi : i.1 < m
          · rw [dif_pos hi]; dsimp only; rw [if_neg (by omega)]
          · rw [dif_neg hi]
      exact_h0LD := fun w => by
        rw [hdelta_eval]
        constructor
        · intro hw
          have hwm : w ⟨m, Nat.lt_succ_self m⟩ = 0 := congrFun hw ⟨0, by decide⟩
          refine ⟨fun j => if h : j.1 = 0 then 0 else w ⟨j.1 - 1, by omega⟩, ?_⟩
          rw [hres_eval]
          funext i
          by_cases hi : i.1 < m
          · rw [dif_pos hi, dif_neg (by dsimp only; omega)]
            exact congrArg w (Fin.ext (by dsimp only; omega))
          · rw [dif_neg hi]
            have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change i.1 = m; have := i.2; omega)
            rw [him, hwm]
        · rintro ⟨v, rfl⟩
          rw [hres_eval]
          funext _
          dsimp only
          rw [dif_neg (Nat.lt_irrefl m)]
      exact_h1O := fun z => by
        constructor
        · intro _
          refine ⟨fun j => if j.1 = m then z ⟨0, by decide⟩ else 0, ?_⟩
          rw [hdelta_eval]
          funext i
          have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by omega)
          subst hi0
          simp
        · intro _
          funext i; exact Fin.elim0 i }
  have hns : ¬ IsSurjective les.res := fun hsurj => by
    obtain ⟨v, hv⟩ := hsurj (fun _ => 1)
    have hm := congrFun hv ⟨m, Nat.lt_succ_self m⟩
    dsimp only [les] at hm
    rw [hres_eval] at hm
    dsimp only at hm
    rw [dif_neg (Nat.lt_irrefl m)] at hm
    exact F2.noConfusion hm
  exact ⟨les, rfl, rfl, rfl, rfl, rfl, Nat.lt_succ_self m, hns⟩

-- ============================================================================
-- Section 5: Counterexample B — Hirzebruch Surface F_1 = Bl_p P^2
-- ============================================================================

private theorem f1_even_rr (a b : Int) : ∃ q : Int, f1Inter a b (a - 2) (b - 3) = 2 * q := by
  dsimp only [f1Inter]
  have hmod : (-(a * (a - 2)) + a * (b - 3) + b * (a - 2)) % 2 = 0 := by
    have h1 : -(a * (a - 2)) + a * (b - 3) + b * (a - 2) = 2 * (a * b - b) - a * (a + 1) := by
      have e1 : a * (a - 2) = a * a - 2 * a := by rw [Int.mul_sub, Int.mul_comm a 2]
      have e2 : a * (b - 3) = a * b - 3 * a := by rw [Int.mul_sub, Int.mul_comm a 3]
      have e3 : b * (a - 2) = a * b - 2 * b := by rw [Int.mul_sub, Int.mul_comm b a, Int.mul_comm b 2]
      have e4 : a * (a + 1) = a * a + a := by rw [Int.mul_add, Int.mul_one]
      have e5 : 2 * (a * b - b) = 2 * (a * b) - 2 * b := Int.mul_sub 2 (a * b) b
      omega
    rw [h1]
    have hprod : ∃ r : Int, a * (a + 1) = 2 * r := by
      rcases Int.emod_two_eq_zero_or_one a with ha | ha
      · refine ⟨(a / 2) * (a + 1), ?_⟩
        have hdiv : a = 2 * (a / 2) := by omega
        rw [← Int.mul_assoc, ← hdiv]
      · refine ⟨a * ((a + 1) / 2), ?_⟩
        have hdiv : a + 1 = 2 * ((a + 1) / 2) := by omega
        rw [Int.mul_left_comm, ← hdiv]
    obtain ⟨r, hr⟩ := hprod
    rw [hr]
    omega
  exact ⟨(-(a * (a - 2)) + a * (b - 3) + b * (a - 2)) / 2, by omega⟩

private theorem f1HilbPoly_formula (a b t : Int) :
    2 * f1HilbPoly a b t = 2 * (a + b) * t + (a * a + a - 2 * (a * b) + 2 * b) := by
  dsimp only [f1HilbPoly]
  obtain ⟨q, hq⟩ := f1_even_rr a b
  have hdiv : -(f1Inter a b (a - 2) (b - 3)) / 2 = -q := by
    rw [hq]; omega
  have hinterH : f1Inter a b 1 2 = a + b := by
    dsimp only [f1Inter]; omega
  rw [hinterH, hdiv]
  have h2q : -2 * q = a * a + a - 2 * (a * b) + 2 * b := by
    dsimp only [f1Inter] at hq
    have e1 : a * (a - 2) = a * a - 2 * a := by rw [Int.mul_sub, Int.mul_comm a 2]
    have e2 : a * (b - 3) = a * b - 3 * a := by rw [Int.mul_sub, Int.mul_comm a 3]
    have e3 : b * (a - 2) = a * b - 2 * b := by rw [Int.mul_sub, Int.mul_comm b a, Int.mul_comm b 2]
    omega
  rw [Int.mul_add, ← Int.mul_assoc]
  omega

private theorem part3_hirzebruch_F1 :
    (∀ a b : Int, ∃ q : Int, f1Inter a b (a - 2) (b - 3) = 2 * q) ∧
    (∀ a b : Int, IsEffectiveF1 a b →
      (∀ t : Int, f1HilbPoly a b t = f1HilbPoly 0 2 t) → a = 0 ∧ b = 2) ∧
    (∀ t : Int, f1HilbPoly 1 1 t + 1 = f1HilbPoly 0 2 t) := by
  refine ⟨f1_even_rr, ?_, ?_⟩
  · intro a b ⟨ha, hb⟩ heq
    have h0 := congrArg (fun x => 2 * x) (heq 0)
    have h1 := congrArg (fun x => 2 * x) (heq 1)
    rw [f1HilbPoly_formula, f1HilbPoly_formula] at h0 h1
    have hsum : a + b = 2 := by omega
    have hcases : (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · omega
    · omega
  · intro t
    have h1 := f1HilbPoly_formula 1 1 t
    have h2 := f1HilbPoly_formula 0 2 t
    omega

-- ============================================================================
-- Section 6: Positive Answers for Smooth Hypersurfaces & Projective Spaces
-- ============================================================================

private theorem part4_koszul_vanishing (K : Type) [Field K] [DecidableEq K]
    (les : DivisorCohomologyLES K)
    (f0 : LinMap K 0 les.h1O) (g0 : LinMap K les.h1O 0)
    (hex : ExactAt f0 g0) :
    les.h1O = 0 ∧ les.h0LD = les.h0L - les.h0O ∧ IsSurjective les.res := by
  have hf0 : HasRank f0 0 := hasRank_of_injective (fun u v _ => funext (fun i => Fin.elim0 i))
  have hg0 : HasRank g0 0 := (isSurjective_iff_hasRank_codom g0).mp (fun w => ⟨fun _ => 0, funext (fun i => Fin.elim0 i)⟩)
  have hh1 : les.h1O = 0 := (exactAt_rank_sum hex hf0 hg0).symm
  have hp1 := (part1_divisor_les K les).2.2.2 hh1
  exact ⟨hh1, hp1.1, hp1.2⟩

-- Binomial coefficient & Hilbert polynomial combinatorics
private theorem binom_zero (a : Nat) : binom a 0 = 1 := by
  cases a <;> rfl

private theorem binom_le_mono : ∀ (a b k : Nat), a ≤ b → binom a k ≤ binom b k
  | a, b, 0, _ => by rw [binom_zero, binom_zero]
  | 0, b, k + 1, _ => by dsimp only [binom]; exact Nat.zero_le _
  | a + 1, 0, _ + 1, hab => by omega
  | a + 1, b + 1, k + 1, hab => by
    dsimp only [binom]
    exact Nat.add_le_add (binom_le_mono a b k (by omega)) (binom_le_mono a b (k + 1) (by omega))

private theorem binom_pos : ∀ (a k : Nat), k ≤ a → 0 < binom a k
  | a, 0, _ => by rw [binom_zero]; exact Nat.zero_lt_one
  | 0, k + 1, hka => by omega
  | a + 1, k + 1, hka => by
    dsimp only [binom]
    exact Nat.add_pos_left (binom_pos a k (by omega)) _

private theorem binom_succ_sub (a k : Nat) :
    binom (a + 1) (k + 1) - binom a (k + 1) = binom a k := by
  dsimp only [binom]
  omega

private theorem binom_diff_step (a e k : Nat) (he : 1 ≤ e) (hae : e ≤ a) :
    binom (a + 1) (k + 1) - binom (a + 1 - e) (k + 1) =
    (binom a (k + 1) - binom (a - e) (k + 1)) + (binom a k - binom (a - e) k) := by
  have h1 : a + 1 - e = (a - e) + 1 := by omega
  rw [h1]
  have hle1 : binom (a - e) (k + 1) ≤ binom a (k + 1) := binom_le_mono _ _ _ (by omega)
  have hle2 : binom (a - e) k ≤ binom a k := binom_le_mono _ _ _ (by omega)
  dsimp only [binom]
  omega

private theorem hypHilbPoly_step (n e t : Nat) (he : 1 ≤ e) (ht : e ≤ t + n + 1) :
    hypHilbPoly n e (t + 1) = hypHilbPoly n e t + (binom (t + n + 1) n - binom (t + n + 1 - e) n) := by
  unfold hypHilbPoly
  have h1 : t + 1 + n + 1 = (t + n + 1) + 1 := by omega
  rw [h1]
  exact binom_diff_step (t + n + 1) e n he ht

private theorem hypHilbPoly_mono (n e t1 t2 : Nat) (he : 1 ≤ e) (ht1 : e ≤ t1 + n + 1) (hle : t1 ≤ t2) :
    hypHilbPoly n e t1 ≤ hypHilbPoly n e t2 := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    have htm : t1 ≤ m := hm
    rw [hypHilbPoly_step n e m he (by omega)]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem hypDivHilbPoly_succ_m (n e m t : Nat) (he : 1 ≤ e) (ht : e + m + 1 ≤ t) :
    hypDivHilbPoly n e (m + 1) t =
    hypDivHilbPoly n e m t + (binom (t - (m + 1) + n + 1) n - binom (t - (m + 1) + n + 1 - e) n) := by
  unfold hypDivHilbPoly
  have h1 : t - m = (t - (m + 1)) + 1 := by omega
  have hstep := hypHilbPoly_step n e (t - (m + 1)) he (by omega)
  rw [← h1] at hstep
  have hmono : hypHilbPoly n e (t - m) ≤ hypHilbPoly n e t :=
    hypHilbPoly_mono n e (t - m) t he (by omega) (by omega)
  omega

private theorem binom_ge_term (n e a : Nat) (hn : 1 ≤ n) (he : 1 ≤ e) (ha : e ≤ a) :
    binom (a - 1) (n - 1) ≤ binom a n - binom (a - e) n := by
  cases n with
  | zero => omega
  | succ n' =>
    have hle : binom (a - e) (n' + 1) ≤ binom (a - 1) (n' + 1) := binom_le_mono _ _ _ (by omega)
    have ha1 : a = (a - 1) + 1 := by omega
    have hpas : binom a (n' + 1) = binom (a - 1) n' + binom (a - 1) (n' + 1) := by
      conv_lhs => rw [ha1]
      rfl
    rw [hpas]
    change binom (a - 1) n' ≤ _
    omega

private theorem hypDivHilbPoly_diff_ge (n e m1 m2 t : Nat)
    (hn : 1 ≤ n) (he : 1 ≤ e) (hlt : m1 < m2) (ht : e + m2 ≤ t) :
    binom (t - m2 + n) (n - 1) ≤ hypDivHilbPoly n e m2 t - hypDivHilbPoly n e m1 t := by
  induction m2 with
  | zero => omega
  | succ m2 ih =>
    have hstep := hypDivHilbPoly_succ_m n e m2 t he (by omega)
    have hterm : binom (t - (m2 + 1) + n) (n - 1) ≤
        binom (t - (m2 + 1) + n + 1) n - binom (t - (m2 + 1) + n + 1 - e) n := by
      have hge := binom_ge_term n e (t - (m2 + 1) + n + 1) hn he (by omega)
      have heq : t - (m2 + 1) + n + 1 - 1 = t - (m2 + 1) + n := by omega
      rwa [heq] at hge
    by_cases heq : m1 = m2
    · subst heq
      rw [hstep]
      omega
    · have hih := ih (by omega) (by omega)
      have hpos : 0 < binom (t - m2 + n) (n - 1) := binom_pos _ _ (by omega)
      rw [hstep]
      omega

private theorem hypDivHilbPoly_strict_mono (n e m1 m2 t : Nat)
    (hn : 1 ≤ n) (he : 1 ≤ e) (hlt : m1 < m2) (ht : e + m2 ≤ t) :
    hypDivHilbPoly n e m1 t < hypDivHilbPoly n e m2 t := by
  have hge := hypDivHilbPoly_diff_ge n e m1 m2 t hn he hlt ht
  have hpos : 0 < binom (t - m2 + n) (n - 1) := binom_pos _ _ (by omega)
  omega

/-- Factorial function for elementary binomial lower bound `k! * C(a + k, k) ≥ (a + 1)^k`. -/
private def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

private theorem fact_pos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => dsimp only [fact]; exact Nat.mul_pos (Nat.succ_pos k) ih

private theorem binom_absorb : ∀ (r s : Nat), (s + 1) * binom (r + 1) (s + 1) = (r + 1) * binom r s
  | 0, 0 => rfl
  | 0, s' + 1 => by
    dsimp only [binom]
    change (s' + 2) * (0 + 0) = 1 * 0
    simp
  | r + 1, 0 => by
    have h1 : ∀ u : Nat, binom u 1 = u := by
      intro u; induction u with | zero => rfl | succ u ihu => dsimp only [binom]; rw [binom_zero, ihu]; omega
    rw [h1 (r + 2), binom_zero, Nat.one_mul, Nat.mul_one]
  | r + 1, s' + 1 => by
    have h1 := binom_absorb r (s' + 1)
    have h2 := binom_absorb r s'
    have hp1 : binom (r + 1 + 1) (s' + 1 + 1) = binom (r + 1) (s' + 1) + binom (r + 1) (s' + 1 + 1) := rfl
    have hp2 : binom (r + 1) (s' + 1) = binom r s' + binom r (s' + 1) := rfl
    rw [hp1, Nat.mul_add, Nat.add_mul (s' + 1) 1, Nat.one_mul, h1, h2, hp2,
      Nat.add_mul (r + 1) 1, Nat.one_mul, Nat.mul_add]
    omega

private theorem binom_mul_fact_ge : ∀ (k a : Nat), a ^ k ≤ fact k * binom (a + k) k
  | 0, a => by rw [binom_zero]; dsimp only [fact]; simp
  | k + 1, a => by
    have habs : (k + 1) * binom (a + k + 1) (k + 1) = (a + k + 1) * binom (a + k) k :=
      binom_absorb (a + k) k
    have h1 : (a + 1) * binom (a + k) k ≤ (k + 1) * binom (a + k + 1) (k + 1) := by
      rw [habs]; exact Nat.mul_le_mul_right _ (by omega)
    have hih := binom_mul_fact_ge k a
    calc a ^ (k + 1)
        = a * a ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (a + 1) * (fact k * binom (a + k) k) := Nat.mul_le_mul (Nat.le_succ a) hih
      _ = fact k * ((a + 1) * binom (a + k) k) := by rw [Nat.mul_left_comm]
      _ ≤ fact k * ((k + 1) * binom (a + k + 1) (k + 1)) := Nat.mul_le_mul_left _ h1
      _ = fact (k + 1) * binom (a + (k + 1)) (k + 1) := by
          dsimp only [fact]; rw [Nat.mul_left_comm, ← Nat.mul_assoc, Nat.add_assoc]

private theorem part5_hypersurface_elimination :
    (∀ (n e m1 m2 : Nat), 1 ≤ n → 1 ≤ e → 1 ≤ m1 → 1 ≤ m2 →
      (∃ T : Nat, ∀ t : Nat, T ≤ t → hypDivHilbPoly n e m1 t = hypDivHilbPoly n e m2 t) →
      m1 = m2) ∧
    (∀ (n e m m' : Nat) (pK : Nat → Nat), 2 ≤ n → 1 ≤ e → 1 ≤ m → 1 ≤ m' →
      (∃ C T1 : Nat, ∀ t : Nat, T1 ≤ t → pK t ≤ C * (t + 1) ^ (n - 2)) →
      (∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → hypDivHilbPoly n e m' t + pK t = hypDivHilbPoly n e m t) →
      m' = m ∧ ∃ T2 : Nat, ∀ t : Nat, T2 ≤ t → pK t = 0) := by
  constructor
  · intro n e m1 m2 hn he _ _ ⟨T, hT⟩
    let t := max T (e + max m1 m2)
    have heq := hT t (Nat.le_max_left _ _)
    by_cases hlt : m1 < m2
    · have hst := hypDivHilbPoly_strict_mono n e m1 m2 t hn he hlt (by
        have h1 : e + max m1 m2 ≤ t := Nat.le_max_right _ _
        have h2 : m2 ≤ max m1 m2 := Nat.le_max_right _ _
        omega)
      omega
    · by_cases hgt : m2 < m1
      · have hst := hypDivHilbPoly_strict_mono n e m2 m1 t hn he hgt (by
          have h1 : e + max m1 m2 ≤ t := Nat.le_max_right _ _
          have h2 : m1 ≤ max m1 m2 := Nat.le_max_left _ _
          omega)
        omega
      · omega
  · intro n e m m' pK hn he _ _ ⟨C, T1, hC⟩ ⟨T0, hT0⟩
    have hmle : m' ≤ m := by
      by_cases hgt : m < m'
      · let t := max T0 (e + m')
        have heq := hT0 t (Nat.le_max_left _ _)
        have hst := hypDivHilbPoly_strict_mono n e m m' t (by omega) he hgt (Nat.le_max_right _ _)
        omega
      · omega
    have hmeq : m' = m := by
      by_cases hlt : m' < m
      · -- Choose t large enough that binom (t - m + n) (n - 1) > C * (t + 1)^(n - 2)
        -- Let a = t - m + 1 so a + (n - 1) = t - m + n.
        -- Choose t ≥ max T0 T1 + e + m + 2 and a ≥ 2 * (m + 1) and a > fact (n - 1) * C * 2^(n - 2)
        let K := fact (n - 1) * C * 2 ^ (n - 2) + 1
        let t := max (max T0 T1) (e + m + 2 * m + K + 2)
        have ht0 : T0 ≤ t := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have ht1 : T1 ≤ t := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have htr : e + m + 2 * m + K + 2 ≤ t := Nat.le_max_right _ _
        have heq := hT0 t ht0
        have hbound := hC t ht1
        have hdiff := hypDivHilbPoly_diff_ge n e m' m t (by omega) he hlt (by omega)
        -- pK t = hypDivHilbPoly n e m t - hypDivHilbPoly n e m' t ≥ binom (t - m + n) (n - 1)
        have hpk_ge : binom (t - m + n) (n - 1) ≤ pK t := by omega
        let a := t - m + 1
        have ha_eq : a + (n - 1) = t - m + n := by omega
        have hbin_ge : a ^ (n - 1) ≤ fact (n - 1) * binom (t - m + n) (n - 1) := by
          rw [← ha_eq]; exact binom_mul_fact_ge (n - 1) a
        have ht1_le : t + 1 ≤ 2 * a := by omega
        have hpow_le : (t + 1) ^ (n - 2) ≤ (2 * a) ^ (n - 2) := Nat.pow_le_pow_left ht1_le (n - 2)
        have h2a_pow : (2 * a) ^ (n - 2) = 2 ^ (n - 2) * a ^ (n - 2) := Nat.mul_pow 2 a (n - 2)
        have ha_pow_succ : a ^ (n - 1) = a * a ^ (n - 2) := by
          rw [show n - 1 = (n - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have ha_gt : fact (n - 1) * C * 2 ^ (n - 2) < a := by omega
        have hapow_pos : 0 < a ^ (n - 2) := Nat.pow_pos (by omega)
        have hstrict : fact (n - 1) * (C * (t + 1) ^ (n - 2)) < a ^ (n - 1) := by
          calc fact (n - 1) * (C * (t + 1) ^ (n - 2))
              ≤ fact (n - 1) * (C * (2 * a) ^ (n - 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_le)
            _ = (fact (n - 1) * C * 2 ^ (n - 2)) * a ^ (n - 2) := by
                rw [h2a_pow, ← Nat.mul_assoc, ← Nat.mul_assoc]
            _ < a * a ^ (n - 2) := Nat.mul_lt_mul_of_pos_right ha_gt hapow_pos
            _ = a ^ (n - 1) := ha_pow_succ.symm
        have hle_pk : fact (n - 1) * binom (t - m + n) (n - 1) ≤ fact (n - 1) * (C * (t + 1) ^ (n - 2)) :=
          Nat.mul_le_mul_left _ (Nat.le_trans hpk_ge hbound)
        omega
      · omega
    refine ⟨hmeq, T0, fun t ht => ?_⟩
    have heq := hT0 t ht
    rw [hmeq] at heq
    omega

end OMA.P_mo_431908

-- ============================================================================
-- Section 7: Final Assembly
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_431908.main :=
  ⟨OMA.P_mo_431908.part1_divisor_les,
   OMA.P_mo_431908.part2_enriques_F2,
   OMA.P_mo_431908.part3_hirzebruch_F1,
   OMA.P_mo_431908.part4_koszul_vanishing,
   OMA.P_mo_431908.part5_hypersurface_elimination⟩
