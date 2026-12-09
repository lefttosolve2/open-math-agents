import OMAStatements.S_mo_507763

namespace OMA.P_mo_507763

open OMA.S_mo_507763

/-! ### Part 1: Local Parity Obstruction via Alternating Involution Orbits -/

private def sumSwap {β : Type} : β ⊕ β → β ⊕ β
  | Sum.inl b => Sum.inr b
  | Sum.inr b => Sum.inl b

private theorem sumSwap_invol {β : Type} (x : β ⊕ β) : sumSwap (sumSwap x) = x := by
  cases x <;> rfl

private theorem sumSwap_no_fix {β : Type} (x : β ⊕ β) : sumSwap x ≠ x := by
  cases x <;> intro h <;> cases h

private def sigmaA {α A : Type} (eA : α ≃ A ⊕ A) : Option α → Option α
  | none => none
  | some a => some (eA.symm (sumSwap (eA a)))

private theorem sigmaA_invol {α A : Type} (eA : α ≃ A ⊕ A) (x : Option α) :
    sigmaA eA (sigmaA eA x) = x := by
  cases x with
  | none => rfl
  | some a =>
    simp only [sigmaA, Equiv.apply_symm_apply, sumSwap_invol, Equiv.symm_apply_apply]

private theorem sigmaA_fix_eq_none {α A : Type} (eA : α ≃ A ⊕ A) {x : Option α}
    (h : sigmaA eA x = x) : x = none := by
  cases x with
  | none => rfl
  | some a =>
    simp only [sigmaA, Option.some.injEq] at h
    have h2 : sumSwap (eA a) = eA a := by
      have := congrArg eA h
      rw [Equiv.apply_symm_apply] at this
      exact this
    exact absurd h2 (sumSwap_no_fix (eA a))

private def tauB {α B : Type} (eB : Option α ≃ B ⊕ B) (x : Option α) : Option α :=
  eB.symm (sumSwap (eB x))

private theorem tauB_invol {α B : Type} (eB : Option α ≃ B ⊕ B) (x : Option α) :
    tauB eB (tauB eB x) = x := by
  simp only [tauB, Equiv.apply_symm_apply, sumSwap_invol, Equiv.symm_apply_apply]

private theorem tauB_no_fix {α B : Type} (eB : Option α ≃ B ⊕ B) (x : Option α) :
    tauB eB x ≠ x := by
  intro h
  have h2 : sumSwap (eB x) = eB x := by
    have := congrArg eB h
    simp only [tauB, Equiv.apply_symm_apply] at this
    exact this
  exact sumSwap_no_fix (eB x) h2

/-- Alternating orbit starting from `none`:
    `orbit 0 = none`, `orbit (n+1) = tauB (orbit n)` if `n` is even,
    and `orbit (n+1) = sigmaA (orbit n)` if `n` is odd. -/
private def orbit {α A B : Type} (eA : α ≃ A ⊕ A) (eB : Option α ≃ B ⊕ B) : Nat → Option α
  | 0 => none
  | n + 1 =>
    if n % 2 = 0 then tauB eB (orbit eA eB n)
    else sigmaA eA (orbit eA eB n)

private theorem orbit_succ_even {α A B : Type} (eA : α ≃ A ⊕ A) (eB : Option α ≃ B ⊕ B)
    {n : Nat} (hn : n % 2 = 0) :
    orbit eA eB (n + 1) = tauB eB (orbit eA eB n) := by
  simp only [orbit, hn, ↓reduceIte]

private theorem orbit_succ_odd {α A B : Type} (eA : α ≃ A ⊕ A) (eB : Option α ≃ B ⊕ B)
    {n : Nat} (hn : n % 2 = 1) :
    orbit eA eB (n + 1) = sigmaA eA (orbit eA eB n) := by
  have hne : n % 2 ≠ 0 := by omega
  simp only [orbit, hne, ↓reduceIte]

private theorem orbit_lt_ne_clean {α A B : Type} (eA : α ≃ A ⊕ A) (eB : Option α ≃ B ⊕ B) :
    ∀ n : Nat, ∀ m : Nat, m < n → orbit eA eB m ≠ orbit eA eB n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih m hm hEq
  cases n with
  | zero => omega
  | succ k =>
    rcases (if hk : k % 2 = 0 then Or.inl hk else Or.inr hk) with hk | hk
    · -- k is even, so orbit (k + 1) = tauB (orbit k)
      rw [orbit_succ_even eA eB hk] at hEq
      rcases (if hm2 : m % 2 = 0 then Or.inl hm2 else Or.inr hm2) with hm2 | hm2
      · -- m is even
        rcases (if hmk : m = k then Or.inl hmk else Or.inr hmk) with hmk | hmk
        · subst hmk
          exact tauB_no_fix eB (orbit eA eB m) hEq.symm
        · have h1 : tauB eB (orbit eA eB m) = orbit eA eB k := by
            have := congrArg (tauB eB) hEq
            rw [tauB_invol] at this
            exact this
          rw [← orbit_succ_even eA eB hm2] at h1
          have hlt : m + 1 < k := by omega
          exact ih k (Nat.lt_succ_self k) (m + 1) hlt h1
      · -- m is odd, so m = j + 1 with j even
        have hm1 : m % 2 = 1 := by omega
        cases m with
        | zero => omega
        | succ j =>
          have hj : j % 2 = 0 := by omega
          rw [orbit_succ_even eA eB hj] at hEq
          have h1 : orbit eA eB j = orbit eA eB k := by
            have := congrArg (tauB eB) hEq
            rw [tauB_invol, tauB_invol] at this
            exact this
          have hlt : j < k := by omega
          exact ih k (Nat.lt_succ_self k) j hlt h1
    · -- k is odd, so orbit (k + 1) = sigmaA (orbit k)
      have hk1 : k % 2 = 1 := by omega
      rw [orbit_succ_odd eA eB hk1] at hEq
      cases m with
      | zero =>
        -- orbit 0 = none = sigmaA (orbit k)
        have h1 : orbit eA eB k = none := by
          have := congrArg (sigmaA eA) hEq.symm
          rw [sigmaA_invol] at this
          exact this
        have hpos : 0 < k := by omega
        exact ih k (Nat.lt_succ_self k) 0 hpos h1.symm
      | succ j =>
        rcases (if hj : j % 2 = 0 then Or.inl hj else Or.inr hj) with hj | hj
        · -- m = j + 1 is odd
          rcases (if hmk : j + 1 = k then Or.inl hmk else Or.inr hmk) with hmk | hmk
          · rw [hmk] at hEq
            have hnone := sigmaA_fix_eq_none eA hEq.symm
            have hpos : 0 < k := by omega
            exact ih k (Nat.lt_succ_self k) 0 hpos hnone.symm
          · have hm1 : (j + 1) % 2 = 1 := by omega
            have h1 : sigmaA eA (orbit eA eB (j + 1)) = orbit eA eB k := by
              have := congrArg (sigmaA eA) hEq
              rw [sigmaA_invol] at this
              exact this
            rw [← orbit_succ_odd eA eB hm1] at h1
            have hlt : j + 2 < k := by omega
            exact ih k (Nat.lt_succ_self k) (j + 2) hlt h1
        · -- m = j + 1 is even, j is odd
          have hj1 : j % 2 = 1 := by omega
          rw [orbit_succ_odd eA eB hj1] at hEq
          have h1 : orbit eA eB j = orbit eA eB k := by
            have := congrArg (sigmaA eA) hEq
            rw [sigmaA_invol, sigmaA_invol] at this
            exact this
          have hlt : j < k := by omega
          exact ih k (Nat.lt_succ_self k) j hlt h1

private theorem orbit_injective {α A B : Type} (eA : α ≃ A ⊕ A) (eB : Option α ≃ B ⊕ B) :
    Function.Injective (orbit eA eB) := by
  intro m n hEq
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · exact absurd hEq (orbit_lt_ne_clean eA eB n m hlt)
  · exact heq
  · exact absurd hEq.symm (orbit_lt_ne_clean eA eB m n hgt)

private theorem local_parity_obstruction (α : Type)
    (h1 : HalfPartitionable α) (h2 : HalfPartitionable (Option α)) :
    IsDedekindInfinite α := by
  rcases h1 with ⟨A, ⟨eA⟩⟩
  rcases h2 with ⟨B, ⟨eB⟩⟩
  have hne : ∀ n : Nat, orbit eA eB (n + 1) ≠ none := fun n h =>
    orbit_lt_ne_clean eA eB (n + 1) 0 (Nat.zero_lt_succ n) h.symm
  let f : Nat → α := fun n =>
    match h : orbit eA eB (n + 1) with
    | none => absurd h (hne n)
    | some a => a
  have hf_spec : ∀ n : Nat, some (f n) = orbit eA eB (n + 1) := by
    intro n
    dsimp only [f]
    split
    · rename_i h; exact absurd h (hne n)
    · rename_i a h; exact h.symm
  refine ⟨f, ?_⟩
  intro m n hEq
  have h0 : orbit eA eB (m + 1) = orbit eA eB (n + 1) := by
    rw [← hf_spec m, ← hf_spec n, hEq]
  exact Nat.succ.inj (orbit_injective eA eB h0)

/-! ### Part 2: Finite Arithmetic Equivalences & Infiniteness Lemmas -/

private def finPredExc {m : Nat} (i₀ : Fin (m + 1)) (x : Fin (m + 1)) (hx : x ≠ i₀) : Fin m :=
  if h : x.val < i₀.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ i₀.val := fun hv => hx (Fin.ext hv)
      omega⟩

private def finSuccIns {m : Nat} (i₀ : Fin (m + 1)) (y : Fin m) : Fin (m + 1) :=
  if y.val < i₀.val then
    ⟨y.val, by omega⟩
  else
    ⟨y.val + 1, by omega⟩

private theorem finSuccIns_ne {m : Nat} (i₀ : Fin (m + 1)) (y : Fin m) :
    finSuccIns i₀ y ≠ i₀ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [finSuccIns] at hv
  rcases (if hlt : y.val < i₀.val then Or.inl hlt else Or.inr hlt) with hlt | hlt
  · simp only [hlt, ↓reduceIte] at hv; omega
  · simp only [hlt, ↓reduceIte] at hv; omega

private theorem finPredExc_finSuccIns {m : Nat} (i₀ : Fin (m + 1)) (y : Fin m) :
    finPredExc i₀ (finSuccIns i₀ y) (finSuccIns_ne i₀ y) = y := by
  apply Fin.ext
  dsimp only [finPredExc, finSuccIns]
  rcases (if h : y.val < i₀.val then Or.inl h else Or.inr h) with h | h
  · simp only [h, ↓reduceIte, ↓reduceDIte]
  · simp only [h, ↓reduceIte]
    have h2 : ¬ (y.val + 1 < i₀.val) := by omega
    simp only [h2, ↓reduceDIte]
    omega

private theorem finPredExc_congr {m : Nat} (i₀ : Fin (m + 1)) {x y : Fin (m + 1)}
    (hx : x ≠ i₀) (hy : y ≠ i₀) (hxy : x = y) :
    finPredExc i₀ x hx = finPredExc i₀ y hy := by
  subst hxy; rfl

private theorem finSuccIns_finPredExc {m : Nat} (i₀ : Fin (m + 1)) (x : Fin (m + 1)) (hx : x ≠ i₀) :
    finSuccIns i₀ (finPredExc i₀ x hx) = x := by
  apply Fin.ext
  dsimp only [finPredExc, finSuccIns]
  have hne : x.val ≠ i₀.val := fun hv => hx (Fin.ext hv)
  rcases (if h : x.val < i₀.val then Or.inl h else Or.inr h) with h | h
  · simp only [h, ↓reduceDIte, ↓reduceIte]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    have h2 : ¬ (x.val - 1 < i₀.val) := by omega
    simp only [h2, ↓reduceIte]
    omega

private theorem isInfinite_option {α : Type} (hα : IsInfinite α) : IsInfinite (Option α) := by
  intro n
  refine ⟨fun e => ?_⟩
  cases n with
  | zero => exact Nat.not_lt_zero (e none).val (e none).isLt
  | succ m =>
    let i₀ : Fin (m + 1) := e none
    have hne : ∀ a : α, e (some a) ≠ i₀ := fun a h => by
      have := e.injective h
      cases this
    have hne_symm : ∀ y : Fin m, e.symm (finSuccIns i₀ y) ≠ none := fun y h => by
      have h1 : finSuccIns i₀ y = e none := by
        rw [← h, Equiv.apply_symm_apply]
      exact finSuccIns_ne i₀ y h1
    let toFun : α → Fin m := fun a => finPredExc i₀ (e (some a)) (hne a)
    let invFun : Fin m → α := fun y =>
      match h : e.symm (finSuccIns i₀ y) with
      | none => absurd h (hne_symm y)
      | some a => a
    have hinv_spec : ∀ y : Fin m, some (invFun y) = e.symm (finSuccIns i₀ y) := by
      intro y
      dsimp only [invFun]
      split
      · rename_i h; exact absurd h (hne_symm y)
      · rename_i a h; exact h.symm
    have e' : α ≃ Fin m := {
      toFun := toFun
      invFun := invFun
      left_inv := fun a => by
        have h1 : some (invFun (toFun a)) = e.symm (finSuccIns i₀ (finPredExc i₀ (e (some a)) (hne a))) :=
          hinv_spec (toFun a)
        rw [finSuccIns_finPredExc, Equiv.symm_apply_apply] at h1
        exact Option.some.inj h1
      right_inv := fun y => by
        dsimp only [toFun]
        have h1 : e (some (invFun y)) = finSuccIns i₀ y := by
          rw [hinv_spec y, Equiv.apply_symm_apply]
        have h2 : finPredExc i₀ (e (some (invFun y))) (hne (invFun y)) =
            finPredExc i₀ (finSuccIns i₀ y) (finSuccIns_ne i₀ y) :=
          finPredExc_congr i₀ (hne (invFun y)) (finSuccIns_ne i₀ y) h1
        rw [h2, finPredExc_finSuccIns]
    }
    exact (hα m).false e'

private def finDoubleEquiv (n : Nat) : Fin (2 * n) ≃ Fin n ⊕ Fin n where
  toFun i :=
    if h : i.val < n then Sum.inl ⟨i.val, h⟩
    else Sum.inr ⟨i.val - n, by omega⟩
  invFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr i => ⟨i.val + n, by omega⟩
  left_inv i := by
    apply Fin.ext
    rcases (if h : i.val < n then Or.inl h else Or.inr h) with h | h
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]; omega
  right_inv x := by
    cases x with
    | inl i =>
      have h : i.val < n := i.isLt
      simp only [h, ↓reduceDIte]
    | inr i =>
      have h : ¬ (i.val + n < n) := by omega
      simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega

private def finProdEquiv (a b : Nat) : Fin (a * b) ≃ Fin a × Fin b where
  toFun i := (⟨i.val / b, by
    have hb : 0 < b := by
      cases b with
      | zero => exact absurd i.isLt (by simp)
      | succ k => exact Nat.zero_lt_succ k
    have hi : i.val < b * a := Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm a b)
    exact Nat.div_lt_of_lt_mul hi⟩,
    ⟨i.val % b, by
      have hb : 0 < b := by
        cases b with
        | zero => exact absurd i.isLt (by simp)
        | succ k => exact Nat.zero_lt_succ k
      exact Nat.mod_lt i.val hb⟩)
  invFun p := ⟨p.1.val * b + p.2.val, by
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have h2 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    have h3 : p.1.val * b + b ≤ a * b := by rw [← Nat.succ_mul]; exact h2
    have h4 : p.2.val < b := p.2.isLt
    omega⟩
  left_inv i := by
    apply Fin.ext
    have hb : 0 < b := by
      cases b with
      | zero => exact absurd i.isLt (by simp)
      | succ k => exact Nat.zero_lt_succ k
    have h := Nat.div_add_mod i.val b
    rw [Nat.mul_comm] at h
    exact h
  right_inv p := by
    rcases p with ⟨x, y⟩
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le y.val) y.isLt
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm x.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt y.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm x.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]

private def sumEquivFin2Prod (β : Type) : β ⊕ β ≃ Fin 2 × β where
  toFun
    | Sum.inl b => (⟨0, by decide⟩, b)
    | Sum.inr b => (⟨1, by decide⟩, b)
  invFun p :=
    if p.1.val = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv x := by cases x <;> rfl
  right_inv p := by
    rcases p with ⟨⟨v, hv⟩, b⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl

private def mySumCongr {α₁ α₂ β₁ β₂ : Type} (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) : α₁ ⊕ α₂ ≃ β₁ ⊕ β₂ where
  toFun | Sum.inl a => Sum.inl (e₁ a) | Sum.inr a => Sum.inr (e₂ a)
  invFun | Sum.inl b => Sum.inl (e₁.symm b) | Sum.inr b => Sum.inr (e₂.symm b)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

private def myProdCongr {α₁ α₂ β₁ β₂ : Type} (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) : α₁ × α₂ ≃ β₁ × β₂ where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun p := (e₁.symm p.1, e₂.symm p.2)
  left_inv p := by rcases p with ⟨a, b⟩; simp
  right_inv p := by rcases p with ⟨a, b⟩; simp

private def myProdAssoc (α β γ : Type) : (α × β) × γ ≃ α × (β × γ) where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun p := ((p.1, p.2.1), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem isInfinite_of_half_equiv {α β : Type} (hα : IsInfinite α) (e : α ≃ β ⊕ β) :
    IsInfinite β := by
  intro m
  refine ⟨fun eβ => ?_⟩
  have e2 : α ≃ Fin (2 * m) :=
    (e.trans (mySumCongr eβ eβ)).trans (finDoubleEquiv m).symm
  exact (hα (2 * m)).false e2

private theorem global_consequences (hpp : HalfPartitionPrinciple) :
    (∀ α : Type, IsInfinite α → IsDedekindInfinite α) ∧
    (∀ α : Type, IsInfinite α → SplitIntoTwoInfinite α) ∧
    (∀ (α : Type) (k : Nat), IsInfinite α → Pow2Partitionable α k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    exact local_parity_obstruction α (hpp α hα) (hpp (Option α) (isInfinite_option hα))
  · intro α hα
    rcases hpp α hα with ⟨β, ⟨e⟩⟩
    exact ⟨β, β, isInfinite_of_half_equiv hα e, isInfinite_of_half_equiv hα e, ⟨e⟩⟩
  · intro α k
    induction k generalizing α with
    | zero =>
      intro _
      refine ⟨α, ⟨{
        toFun := fun a => (⟨0, by decide⟩, a)
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun p => by
          rcases p with ⟨⟨v, hv⟩, a⟩
          match v, hv with
          | 0, _ => rfl
      }⟩⟩
    | succ k ih =>
      intro hα
      rcases ih α hα with ⟨β, ⟨e1⟩⟩
      have hβ : IsInfinite β := by
        intro m
        refine ⟨fun eβ => ?_⟩
        have eProd : α ≃ Fin (2 ^ k * m) :=
          (e1.trans (myProdCongr (Equiv.refl (Fin (2 ^ k))) eβ)).trans (finProdEquiv (2 ^ k) m).symm
        exact (hα (2 ^ k * m)).false eProd
      rcases hpp β hβ with ⟨γ, ⟨e2⟩⟩
      have eStep : α ≃ Fin (2 ^ k * 2) × γ :=
        ((e1.trans (myProdCongr (Equiv.refl (Fin (2 ^ k))) (e2.trans (sumEquivFin2Prod γ)))).trans
          (myProdAssoc (Fin (2 ^ k)) (Fin 2) γ).symm).trans
          (myProdCongr (finProdEquiv (2 ^ k) 2).symm (Equiv.refl γ))
      exact ⟨γ, ⟨eStep⟩⟩

/-! ### Part 3: Constructive Pigeonhole & Exact Finite Parity Boundary -/

private theorem no_inj_nat_fin : ∀ m : Nat, ∀ f : Nat → Fin m, ¬ Function.Injective f := by
  intro m
  induction m with
  | zero =>
    intro f _
    exact Nat.not_lt_zero (f 0).val (f 0).isLt
  | succ m ih =>
    intro f hf
    let i₀ : Fin (m + 1) := f 0
    have hne : ∀ k : Nat, f (k + 1) ≠ i₀ := fun k h => by
      have := hf h
      omega
    let g : Nat → Fin m := fun k => finPredExc i₀ (f (k + 1)) (hne k)
    have hg : Function.Injective g := by
      intro a b hEq
      have h1 : finSuccIns i₀ (g a) = finSuccIns i₀ (g b) := congrArg (finSuccIns i₀) hEq
      simp only [g, finSuccIns_finPredExc] at h1
      exact Nat.succ.inj (hf h1)
    exact ih g hg

private def optionFinEquiv (m : Nat) : Option (Fin m) ≃ Fin (m + 1) where
  toFun
    | none => ⟨m, Nat.lt_succ_self m⟩
    | some i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  invFun j :=
    if h : j.val < m then some ⟨j.val, h⟩ else none
  left_inv x := by
    cases x with
    | none =>
      have h : ¬ (m < m) := Nat.lt_irrefl m
      simp only [h, ↓reduceDIte]
    | some i =>
      have h : i.val < m := i.isLt
      simp only [h, ↓reduceDIte]
  right_inv j := by
    apply Fin.ext
    rcases (if h : j.val < m then Or.inl h else Or.inr h) with h | h
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]; omega

private theorem finite_parity_boundary :
    (∀ n : Nat, HalfPartitionable (Fin (2 * n))) ∧
    (∀ n : Nat, ¬ HalfPartitionable (Fin (2 * n + 1))) := by
  refine ⟨fun n => ⟨Fin n, ⟨finDoubleEquiv n⟩⟩, ?_⟩
  intro n hOdd
  have hEven : HalfPartitionable (Fin (2 * n)) := ⟨Fin n, ⟨finDoubleEquiv n⟩⟩
  have hOpt : HalfPartitionable (Option (Fin (2 * n))) := by
    rcases hOdd with ⟨B, ⟨eB⟩⟩
    exact ⟨B, ⟨(optionFinEquiv (2 * n)).trans eB⟩⟩
  rcases local_parity_obstruction (Fin (2 * n)) hEven hOpt with ⟨f, hf⟩
  exact no_inj_nat_fin (2 * n) f hf

/-! ### Part 4: Positive Witness (`Nat`) -/

private def natHalfEquiv : Nat ≃ Nat ⊕ Nat where
  toFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  invFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  left_inv n := by
    rcases (if h : n % 2 = 0 then Or.inl h else Or.inr h) with h | h
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  right_inv x := by
    cases x with
    | inl k =>
      have h : (2 * k) % 2 = 0 := by omega
      simp only [h, ↓reduceIte]
      congr 1; omega
    | inr k =>
      have h : ¬ ((2 * k + 1) % 2 = 0) := by omega
      simp only [h, ↓reduceIte]
      congr 1; omega

private theorem nat_witness :
    IsInfinite Nat ∧ HalfPartitionable Nat ∧ IsDedekindInfinite Nat := by
  refine ⟨?_, ⟨Nat, ⟨natHalfEquiv⟩⟩, ⟨id, fun _ _ h => h⟩⟩
  intro n
  refine ⟨fun e => no_inj_nat_fin n e e.injective⟩

end OMA.P_mo_507763

theorem OMA.solution : type_of% @OMA.S_mo_507763.main :=
  ⟨OMA.P_mo_507763.local_parity_obstruction,
   OMA.P_mo_507763.global_consequences,
   OMA.P_mo_507763.finite_parity_boundary,
   OMA.P_mo_507763.nat_witness⟩
