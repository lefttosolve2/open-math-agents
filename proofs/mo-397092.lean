import OMAStatements.S_mo_397092

namespace OMA.P_mo_397092

open OMA.S_mo_397092

/-! ### Core universal algebra lemmas -/

private theorem evalTerm_hom {L : Signature} {n : ℕ} {A B : Alg L}
    (f : AlgHom A B) (env : Fin n → A.carrier) (t : Term L n) :
    f.toFun (evalTerm A env t) = evalTerm B (fun i => f.toFun (env i)) t := by
  induction t with
  | var i => rfl
  | app op args ih =>
    dsimp only [evalTerm]
    rw [f.map_op]
    congr 1
    funext i
    exact ih i

private theorem evalTerm_prod {L : Signature} {n : ℕ} {I : Type}
    (F : I → Alg L) (env : Fin n → (AlgProd I F).carrier) (t : Term L n) (i : I) :
    evalTerm (AlgProd I F) env t i = evalTerm (F i) (fun j => env j i) t := by
  induction t with
  | var j => rfl
  | app op args ih =>
    dsimp only [evalTerm, AlgProd]
    congr 1
    funext j
    exact ih j

private theorem evalTerm_ite {L : Signature} {n : ℕ} (A : Alg L) (env : Fin n → A.carrier)
    (p : Prop) [Decidable p] (t₁ t₂ : Term L n) :
    evalTerm A env (if p then t₁ else t₂) = if p then evalTerm A env t₁ else evalTerm A env t₂ := by
  split <;> rfl

private theorem surj_lift_fin {α β : Type} {f : α → β} (hf : Function.Surjective f) :
    ∀ (n : ℕ) (v : Fin n → β), ∃ u : Fin n → α, ∀ i, f (u i) = v i
  | 0, _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | n + 1, v => by
    rcases surj_lift_fin hf n (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨u, hu⟩
    rcases hf (v ⟨n, Nat.lt_succ_self n⟩) with ⟨a, ha⟩
    refine ⟨fun i => if h : i.val < n then u ⟨i.val, h⟩ else a, ?_⟩
    intro i
    by_cases h : i.val < n
    · simp only [dif_pos h]
      exact hu ⟨i.val, h⟩
    · simp only [dif_neg h]
      have hi : i = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        show i.val = n
        have := i.isLt
        omega
      rw [hi]
      exact ha

private theorem extendEnv_comp {α β : Type} {k : ℕ} (f : α → β)
    (xs : Fin k → α) (y : α) :
    (fun j => f (extendEnv xs y j)) = extendEnv (fun i => f (xs i)) (f y) := by
  funext j
  dsimp only [extendEnv]
  split <;> rfl

private theorem satisfiesSpec_hom {L : Signature} {k : ℕ} {S : ImplicitOpSpec L k}
    {A B : Alg L} (f : AlgHom A B) {xs : Fin k → A.carrier} {y : A.carrier}
    (h : SatisfiesSpec S A xs y) :
    SatisfiesSpec S B (fun i => f.toFun (xs i)) (f.toFun y) := by
  intro i
  rw [← extendEnv_comp f.toFun xs y, ← evalTerm_hom f, ← evalTerm_hom f, h i]

/-! ### Part 1: Every equational variety is HSP-closed -/

private theorem part1 (L : Signature) (E : Type) (eqs : E → Equation L) :
    IsHSPClosed (Variety L E eqs) := by
  refine ⟨?_, ?_, ?_⟩
  · -- ClosedH
    intro A B hA ⟨f, hf⟩ e env
    rcases surj_lift_fin hf (eqs e).nvars env with ⟨u, hu⟩
    have hfun : (fun i => f.toFun (u i)) = env := funext hu
    rw [← hfun, ← evalTerm_hom f, ← evalTerm_hom f, hA e u]
  · -- ClosedS
    intro A B hB ⟨f, hf⟩ e env
    apply hf
    rw [evalTerm_hom f, evalTerm_hom f]
    exact hB e (fun i => f.toFun (env i))
  · -- ClosedP
    intro I F hF e env
    funext i
    rw [evalTerm_prod, evalTerm_prod]
    exact hF i e (fun j => env j i)

/-! ### Part 2: Universal theorem for functional implicit language expansions -/

private theorem part2 (L : Signature) (E : Type) (eqs : E → Equation L)
    (k : ℕ) (S : ImplicitOpSpec L k)
    (hfunc : IsFunctionalOn (Variety L E eqs) S) :
    (∀ (A B : Alg (ExpandSig L k)),
      ExpandedVariety (Variety L E eqs) S A →
      ExpandedVariety (Variety L E eqs) S B →
      ∀ (f : AlgHom (reduct A) (reduct B)) (xs : Fin k → A.carrier),
        f.toFun (A.eval none xs) = B.eval none (fun i => f.toFun (xs i))) ∧
    (∀ (A₁ A₂ : Alg (ExpandSig L k)),
      ExpandedVariety (Variety L E eqs) S A₁ →
      ExpandedVariety (Variety L E eqs) S A₂ →
      reduct A₁ = reduct A₂ →
      A₁ = A₂) ∧
    ClosedH (NearSubvariety (Variety L E eqs) S) ∧
    ClosedP (NearSubvariety (Variety L E eqs) S) ∧
    (IsHSPClosed (NearSubvariety (Variety L E eqs) S) ↔
      ClosedS (NearSubvariety (Variety L E eqs) S)) := by
  have hHSP := part1 L E eqs
  have hfull : ∀ (A B : Alg (ExpandSig L k)),
      ExpandedVariety (Variety L E eqs) S A →
      ExpandedVariety (Variety L E eqs) S B →
      ∀ (f : AlgHom (reduct A) (reduct B)) (xs : Fin k → A.carrier),
        f.toFun (A.eval none xs) = B.eval none (fun i => f.toFun (xs i)) := by
    intro A B hA hB f xs
    have h1 := satisfiesSpec_hom f (hA.2 xs)
    have h2 := hB.2 (fun i => f.toFun (xs i))
    exact hfunc (reduct B) hB.1 (fun i => f.toFun (xs i)) _ _ h1 h2
  have huniq : ∀ (A₁ A₂ : Alg (ExpandSig L k)),
      ExpandedVariety (Variety L E eqs) S A₁ →
      ExpandedVariety (Variety L E eqs) S A₂ →
      reduct A₁ = reduct A₂ →
      A₁ = A₂ := by
    intro A₁ A₂ hA₁ hA₂ hred
    cases A₁ with
    | mk c₁ e₁ =>
      cases A₂ with
      | mk c₂ e₂ =>
        have hc : c₁ = c₂ := congrArg Alg.carrier hred
        subst hc
        have he_some_fn : (fun op => e₁ (some op)) = (fun op => e₂ (some op)) := by
          dsimp only [reduct] at hred
          injection hred
        have he_some : ∀ (op : L.Op) (v : Fin (L.arity op) → c₁),
            e₁ (some op) v = e₂ (some op) v := fun op v =>
          congrFun (congrFun he_some_fn op) v
        let idHom : AlgHom (reduct ⟨c₁, e₁⟩) (reduct ⟨c₁, e₂⟩) :=
          ⟨fun x => x, fun op v => he_some op v⟩
        have he_none : ∀ xs : Fin k → c₁, e₁ none xs = e₂ none xs := fun xs =>
          hfull ⟨c₁, e₁⟩ ⟨c₁, e₂⟩ hA₁ hA₂ idHom xs
        congr 1
        funext op v
        cases op with
        | none => exact he_none v
        | some op => exact he_some op v
  have hH : ClosedH (NearSubvariety (Variety L E eqs) S) := by
    intro A B hA ⟨f, hf⟩
    refine ⟨hHSP.1 A B hA.1 ⟨f, hf⟩, ?_⟩
    intro xs
    rcases surj_lift_fin hf k xs with ⟨as, has⟩
    rcases hA.2 as with ⟨y, hy⟩
    refine ⟨f.toFun y, ?_⟩
    have hxs : (fun i => f.toFun (as i)) = xs := funext has
    rw [← hxs]
    exact satisfiesSpec_hom f hy
  have hP : ClosedP (NearSubvariety (Variety L E eqs) S) := by
    intro I F hF
    refine ⟨hHSP.2.2 I F (fun i => (hF i).1), ?_⟩
    intro xs
    let y : (AlgProd I F).carrier :=
      fun i => Classical.choose ((hF i).2 (fun j => xs j i))
    have hy : ∀ i : I, SatisfiesSpec S (F i) (fun j => xs j i) (y i) :=
      fun i => Classical.choose_spec ((hF i).2 (fun j => xs j i))
    refine ⟨y, ?_⟩
    intro idx
    funext i
    rw [evalTerm_prod, evalTerm_prod]
    have hcomp : (fun j => extendEnv xs y j i) = extendEnv (fun j => xs j i) (y i) := by
      funext j
      dsimp only [extendEnv]
      by_cases h : j.val < k
      · simp only [dif_pos h]
      · simp only [dif_neg h]
    rw [hcomp]
    exact hy i idx
  exact ⟨hfull, huniq, hH, hP, ⟨fun h => h.2.1, fun hS => ⟨hH, hS, hP⟩⟩⟩

/-! ### Part 3: Groups inside Monoids -/

private def natMon : Alg monoidSig where
  carrier := ℕ
  eval
    | .mul, v => v ⟨0, Nat.zero_lt_two⟩ + v ⟨1, Nat.one_lt_two⟩
    | .one, _ => 0

private def intMon : Alg monoidSig where
  carrier := ℤ
  eval
    | .mul, v => v ⟨0, Nat.zero_lt_two⟩ + v ⟨1, Nat.one_lt_two⟩
    | .one, _ => 0

private theorem part3 :
    IsFunctionalOn monoidVariety groupSpec ∧
      ¬ ClosedS (NearSubvariety monoidVariety groupSpec) := by
  constructor
  · intro A hA xs y₁ y₂ h₁ h₂
    let mul (a b : A.carrier) : A.carrier :=
      A.eval .mul (fun i => if i.val = 0 then a else b)
    let one : A.carrier := A.eval .one (fun i => Fin.elim0 i)
    have hassoc : ∀ a b c : A.carrier, mul (mul a b) c = mul a (mul b c) := fun a b c => by
      have h := hA ⟨0, by omega⟩ (fun i => if i.val = 0 then a else if i.val = 1 then b else c)
      dsimp only [monoidEqs, binTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm] at h
      exact h
    have hone_mul : ∀ a : A.carrier, mul one a = a := fun a => by
      have h := hA ⟨1, by omega⟩ (fun _ => a)
      dsimp only [monoidEqs, binTerm, nullTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm] at h
      have h0 : A.eval .one (fun i => evalTerm A (fun _ : Fin 1 => a) (Fin.elim0 i)) = one := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0] at h
      exact h
    have hmul_one : ∀ a : A.carrier, mul a one = a := fun a => by
      have h := hA ⟨2, by omega⟩ (fun _ => a)
      dsimp only [monoidEqs, binTerm, nullTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm] at h
      have h0 : A.eval .one (fun i => evalTerm A (fun _ : Fin 1 => a) (Fin.elim0 i)) = one := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0] at h
      exact h
    have h1l : mul y₁ (xs ⟨0, by omega⟩) = one := by
      have h := h₁ ⟨1, by omega⟩
      dsimp only [groupSpec, binTerm, nullTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm, extendEnv] at h
      have h0 : A.eval .one (fun i => evalTerm A (extendEnv xs y₁) (Fin.elim0 i)) = one := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0] at h
      exact h
    have h2r : mul (xs ⟨0, by omega⟩) y₂ = one := by
      have h := h₂ ⟨0, by omega⟩
      dsimp only [groupSpec, binTerm, nullTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm, extendEnv] at h
      have h0 : A.eval .one (fun i => evalTerm A (extendEnv xs y₂) (Fin.elim0 i)) = one := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0] at h
      exact h
    calc y₁ = mul y₁ one := (hmul_one y₁).symm
      _ = mul y₁ (mul (xs ⟨0, by omega⟩) y₂) := by rw [h2r]
      _ = mul (mul y₁ (xs ⟨0, by omega⟩)) y₂ := (hassoc y₁ (xs ⟨0, by omega⟩) y₂).symm
      _ = mul one y₂ := by rw [h1l]
      _ = y₂ := hone_mul y₂
  · intro hS
    have hint_mon : monoidVariety intMon := by
      intro e env
      match e with
      | ⟨0, _⟩ => exact Int.add_assoc _ _ _
      | ⟨1, _⟩ => exact Int.zero_add _
      | ⟨2, _⟩ => exact Int.add_zero _
    have hint_grp : NearSubvariety monoidVariety groupSpec intMon := by
      refine ⟨hint_mon, ?_⟩
      intro xs
      let x : ℤ := xs ⟨0, by omega⟩
      refine ⟨(-x : ℤ), ?_⟩
      intro i
      match i with
      | ⟨0, _⟩ => exact Int.add_right_neg x
      | ⟨1, _⟩ => exact Int.add_left_neg x
    have hsub : IsSubAlg natMon intMon := by
      refine ⟨⟨Int.ofNat, ?_⟩, fun _ _ h => Int.ofNat.inj h⟩
      intro op v
      cases op with
      | mul => rfl
      | one => rfl
    have hnat_grp : NearSubvariety monoidVariety groupSpec natMon :=
      hS natMon intMon hint_grp hsub
    rcases hnat_grp.2 (fun _ => (1 : ℕ)) with ⟨y, hy⟩
    let y' : ℕ := y
    have h0 : (1 : ℕ) + y' = 0 := hy ⟨0, by omega⟩
    omega

/-! ### Part 4: Commutative von Neumann regular rings inside Commutative Rings -/

private def intRing : Alg commRingSig where
  carrier := ℤ
  eval
    | .add, v => v ⟨0, Nat.zero_lt_two⟩ + v ⟨1, Nat.one_lt_two⟩
    | .zero, _ => 0
    | .neg, v => -(v ⟨0, Nat.zero_lt_one⟩)
    | .mul, v => v ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩
    | .one, _ => 1

private def ratRing : Alg commRingSig where
  carrier := ℚ
  eval
    | .add, v => v ⟨0, Nat.zero_lt_two⟩ + v ⟨1, Nat.one_lt_two⟩
    | .zero, _ => 0
    | .neg, v => -(v ⟨0, Nat.zero_lt_one⟩)
    | .mul, v => v ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩
    | .one, _ => 1

private theorem part4 :
    IsFunctionalOn commRingVariety vnrSpec ∧
      ¬ ClosedS (NearSubvariety commRingVariety vnrSpec) := by
  constructor
  · intro A hA xs y₁ y₂ h₁ h₂
    let mul (a b : A.carrier) : A.carrier :=
      A.eval .mul (fun i => if i.val = 0 then a else b)
    have hassoc : ∀ a b c : A.carrier, mul (mul a b) c = mul a (mul b c) := fun a b c => by
      have h := hA ⟨4, by omega⟩ (fun i => if i.val = 0 then a else if i.val = 1 then b else c)
      dsimp only [commRingEqs, binTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm] at h
      exact h
    have hcomm : ∀ a b : A.carrier, mul a b = mul b a := fun a b => by
      have h := hA ⟨5, by omega⟩ (fun i => if i.val = 0 then a else b)
      dsimp only [commRingEqs, binTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm] at h
      exact h
    let x := xs ⟨0, by omega⟩
    have h1a : mul (mul x x) y₁ = x := by
      have h := h₁ ⟨0, by omega⟩
      dsimp only [vnrSpec, binTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm, extendEnv] at h
      exact h
    have h1b : mul (mul y₁ y₁) x = y₁ := by
      have h := h₁ ⟨1, by omega⟩
      dsimp only [vnrSpec, binTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm, extendEnv] at h
      exact h
    have h2a : mul (mul x x) y₂ = x := by
      have h := h₂ ⟨0, by omega⟩
      dsimp only [vnrSpec, binTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm, extendEnv] at h
      exact h
    have h2b : mul (mul y₂ y₂) x = y₂ := by
      have h := h₂ ⟨1, by omega⟩
      dsimp only [vnrSpec, binTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm, extendEnv] at h
      exact h
    have hy1 : y₁ = mul y₁ (mul x y₂) := by
      calc y₁ = mul (mul y₁ y₁) x := h1b.symm
        _ = mul (mul y₁ y₁) (mul (mul x x) y₂) := by rw [h2a]
        _ = mul y₁ (mul y₁ (mul (mul x x) y₂)) := hassoc _ _ _
        _ = mul y₁ (mul (mul y₁ (mul x x)) y₂) := by rw [← hassoc y₁ (mul x x) y₂]
        _ = mul y₁ (mul (mul (mul x x) y₁) y₂) := by rw [hcomm y₁ (mul x x)]
        _ = mul y₁ (mul x y₂) := by rw [h1a]
    have hy2 : y₂ = mul y₂ (mul x y₁) := by
      calc y₂ = mul (mul y₂ y₂) x := h2b.symm
        _ = mul (mul y₂ y₂) (mul (mul x x) y₁) := by rw [h1a]
        _ = mul y₂ (mul y₂ (mul (mul x x) y₁)) := hassoc _ _ _
        _ = mul y₂ (mul (mul y₂ (mul x x)) y₁) := by rw [← hassoc y₂ (mul x x) y₁]
        _ = mul y₂ (mul (mul (mul x x) y₂) y₁) := by rw [hcomm y₂ (mul x x)]
        _ = mul y₂ (mul x y₁) := by rw [h2a]
    calc y₁ = mul y₁ (mul x y₂) := hy1
      _ = mul (mul y₁ x) y₂ := (hassoc _ _ _).symm
      _ = mul y₂ (mul y₁ x) := hcomm _ _
      _ = mul y₂ (mul x y₁) := by rw [hcomm y₁ x]
      _ = y₂ := hy2.symm
  · intro hS
    have hrat_ring : commRingVariety ratRing := by
      intro e env
      match e with
      | ⟨0, _⟩ => exact Rat.add_assoc _ _ _
      | ⟨1, _⟩ => exact Rat.add_comm _ _
      | ⟨2, _⟩ => exact Rat.zero_add _
      | ⟨3, _⟩ =>
        dsimp only [commRingEqs, ratRing] at env
        show -(env ⟨0, by omega⟩) + env ⟨0, by omega⟩ = 0
        rw [Rat.add_comm]
        exact Rat.add_neg_cancel _
      | ⟨4, _⟩ => exact Rat.mul_assoc _ _ _
      | ⟨5, _⟩ => exact Rat.mul_comm _ _
      | ⟨6, _⟩ => exact Rat.one_mul _
      | ⟨7, _⟩ => exact Rat.mul_add _ _ _
    have hrat_vnr : NearSubvariety commRingVariety vnrSpec ratRing := by
      refine ⟨hrat_ring, ?_⟩
      intro xs
      let x : ℚ := xs ⟨0, by omega⟩
      by_cases hx : x = 0
      · refine ⟨(0 : ℚ), ?_⟩
        intro i
        match i with
        | ⟨0, _⟩ =>
          show (x * x) * 0 = x
          rw [hx, Rat.mul_zero]
        | ⟨1, _⟩ =>
          show ((0 : ℚ) * 0) * x = 0
          rw [hx, Rat.mul_zero]
      · refine ⟨(x⁻¹ : ℚ), ?_⟩
        intro i
        match i with
        | ⟨0, _⟩ =>
          show (x * x) * x⁻¹ = x
          rw [Rat.mul_assoc, Rat.mul_inv_cancel x hx, Rat.mul_one]
        | ⟨1, _⟩ =>
          show (x⁻¹ * x⁻¹) * x = x⁻¹
          rw [Rat.mul_assoc, Rat.mul_comm x⁻¹ x, Rat.mul_inv_cancel x hx, Rat.mul_one]
    have hsub : IsSubAlg intRing ratRing := by
      refine ⟨⟨fun z : ℤ => (z : ℚ), ?_⟩, ?_⟩
      · intro op v
        cases op with
        | add => exact Rat.intCast_add _ _
        | zero => rfl
        | neg => exact Rat.intCast_neg _
        | mul => exact Rat.intCast_mul _ _
        | one => rfl
      · intro a b hab
        exact Rat.intCast_inj.mp hab
    have hint_vnr : NearSubvariety commRingVariety vnrSpec intRing :=
      hS intRing ratRing hrat_vnr hsub
    rcases hint_vnr.2 (fun _ => (2 : ℤ)) with ⟨y, hy⟩
    let y' : ℤ := y
    have h0 : ((2 : ℤ) * 2) * y' = 2 := hy ⟨0, by omega⟩
    omega

/-! ### Part 5: Boolean algebras inside Bounded Distributive Lattices -/

private def chain3 : Alg bdlSig where
  carrier := Fin 3
  eval
    | .meet, v => if v ⟨0, Nat.zero_lt_two⟩ ≤ v ⟨1, Nat.one_lt_two⟩ then v ⟨0, Nat.zero_lt_two⟩ else v ⟨1, Nat.one_lt_two⟩
    | .join, v => if v ⟨0, Nat.zero_lt_two⟩ ≤ v ⟨1, Nat.one_lt_two⟩ then v ⟨1, Nat.one_lt_two⟩ else v ⟨0, Nat.zero_lt_two⟩
    | .bot, _ => ⟨0, by decide⟩
    | .top, _ => ⟨2, by decide⟩

private def boolSq : Alg bdlSig where
  carrier := Bool × Bool
  eval
    | .meet, v => ((v ⟨0, Nat.zero_lt_two⟩).1 && (v ⟨1, Nat.one_lt_two⟩).1, (v ⟨0, Nat.zero_lt_two⟩).2 && (v ⟨1, Nat.one_lt_two⟩).2)
    | .join, v => ((v ⟨0, Nat.zero_lt_two⟩).1 || (v ⟨1, Nat.one_lt_two⟩).1, (v ⟨0, Nat.zero_lt_two⟩).2 || (v ⟨1, Nat.one_lt_two⟩).2)
    | .bot, _ => (false, false)
    | .top, _ => (true, true)

private def embedChain3 : Fin 3 → Bool × Bool
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (true, false)
  | ⟨2, _⟩ => (true, true)

private theorem part5 :
    IsFunctionalOn bdlVariety boolSpec ∧
      ¬ ClosedS (NearSubvariety bdlVariety boolSpec) := by
  constructor
  · intro A hA xs y₁ y₂ h₁ h₂
    let meet (a b : A.carrier) : A.carrier :=
      A.eval .meet (fun i => if i.val = 0 then a else b)
    let join (a b : A.carrier) : A.carrier :=
      A.eval .join (fun i => if i.val = 0 then a else b)
    let bot : A.carrier := A.eval .bot (fun i => Fin.elim0 i)
    let top : A.carrier := A.eval .top (fun i => Fin.elim0 i)
    have hm_comm : ∀ a b, meet a b = meet b a := fun a b => by
      have h := hA ⟨1, by omega⟩ (fun i => if i.val = 0 then a else b)
      dsimp only [bdlEqs, binTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm] at h
      exact h
    have hj_comm : ∀ a b, join a b = join b a := fun a b => by
      have h := hA ⟨4, by omega⟩ (fun i => if i.val = 0 then a else b)
      dsimp only [bdlEqs, binTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm] at h
      exact h
    have hdist : ∀ a b c, meet a (join b c) = join (meet a b) (meet a c) := fun a b c => by
      have h := hA ⟨8, by omega⟩ (fun i => if i.val = 0 then a else if i.val = 1 then b else c)
      dsimp only [bdlEqs, binTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm] at h
      exact h
    have hm_top : ∀ a, meet a top = a := fun a => by
      have h := hA ⟨9, by omega⟩ (fun _ => a)
      dsimp only [bdlEqs, binTerm, nullTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm] at h
      have h0 : A.eval .top (fun i => evalTerm A (fun _ : Fin 1 => a) (Fin.elim0 i)) = top := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0] at h
      exact h
    have hj_bot : ∀ a, join a bot = a := fun a => by
      have h := hA ⟨10, by omega⟩ (fun _ => a)
      dsimp only [bdlEqs, binTerm, nullTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm] at h
      have h0 : A.eval .bot (fun i => evalTerm A (fun _ : Fin 1 => a) (Fin.elim0 i)) = bot := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0] at h
      exact h
    let x := xs ⟨0, by omega⟩
    have h1m : meet x y₁ = bot := by
      have h := h₁ ⟨0, by omega⟩
      dsimp only [boolSpec, binTerm, nullTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm, extendEnv] at h
      have h0 : A.eval .bot (fun i => evalTerm A (extendEnv xs y₁) (Fin.elim0 i)) = bot := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0] at h
      exact h
    have h1j : join x y₁ = top := by
      have h := h₁ ⟨1, by omega⟩
      dsimp only [boolSpec, binTerm, nullTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm, extendEnv] at h
      have h0 : A.eval .top (fun i => evalTerm A (extendEnv xs y₁) (Fin.elim0 i)) = top := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0] at h
      exact h
    have h2m : meet x y₂ = bot := by
      have h := h₂ ⟨0, by omega⟩
      dsimp only [boolSpec, binTerm, nullTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm, extendEnv] at h
      have h0 : A.eval .bot (fun i => evalTerm A (extendEnv xs y₂) (Fin.elim0 i)) = bot := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0] at h
      exact h
    have h2j : join x y₂ = top := by
      have h := h₂ ⟨1, by omega⟩
      dsimp only [boolSpec, binTerm, nullTerm, evalTerm] at h
      simp only [evalTerm_ite, evalTerm, extendEnv] at h
      have h0 : A.eval .top (fun i => evalTerm A (extendEnv xs y₂) (Fin.elim0 i)) = top := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0] at h
      exact h
    have hy1 : y₁ = meet y₁ y₂ := by
      calc y₁ = meet y₁ top := (hm_top y₁).symm
        _ = meet y₁ (join x y₂) := by rw [h2j]
        _ = join (meet y₁ x) (meet y₁ y₂) := hdist y₁ x y₂
        _ = join (meet x y₁) (meet y₁ y₂) := by rw [hm_comm y₁ x]
        _ = join bot (meet y₁ y₂) := by rw [h1m]
        _ = join (meet y₁ y₂) bot := hj_comm _ _
        _ = meet y₁ y₂ := hj_bot _
    have hy2 : y₂ = meet y₂ y₁ := by
      calc y₂ = meet y₂ top := (hm_top y₂).symm
        _ = meet y₂ (join x y₁) := by rw [h1j]
        _ = join (meet y₂ x) (meet y₂ y₁) := hdist y₂ x y₁
        _ = join (meet x y₂) (meet y₂ y₁) := by rw [hm_comm y₂ x]
        _ = join bot (meet y₂ y₁) := by rw [h2m]
        _ = join (meet y₂ y₁) bot := hj_comm _ _
        _ = meet y₂ y₁ := hj_bot _
    calc y₁ = meet y₁ y₂ := hy1
      _ = meet y₂ y₁ := hm_comm _ _
      _ = y₂ := hy2.symm
  · intro hS
    have hbool_bdl : bdlVariety boolSq := by
      intro e env
      match e with
      | ⟨0, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        rcases h1 : (env ⟨1, by omega⟩ : Bool × Bool) with ⟨b1, b2⟩
        rcases h2 : (env ⟨2, by omega⟩ : Bool × Bool) with ⟨c1, c2⟩
        change (((env ⟨0, by omega⟩).1 && (env ⟨1, by omega⟩).1) && (env ⟨2, by omega⟩).1,
                ((env ⟨0, by omega⟩).2 && (env ⟨1, by omega⟩).2) && (env ⟨2, by omega⟩).2) =
               ((env ⟨0, by omega⟩).1 && ((env ⟨1, by omega⟩).1 && (env ⟨2, by omega⟩).1),
                (env ⟨0, by omega⟩).2 && ((env ⟨1, by omega⟩).2 && (env ⟨2, by omega⟩).2))
        rw [h0, h1, h2]
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
      | ⟨1, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        rcases h1 : (env ⟨1, by omega⟩ : Bool × Bool) with ⟨b1, b2⟩
        change ((env ⟨0, by omega⟩).1 && (env ⟨1, by omega⟩).1, (env ⟨0, by omega⟩).2 && (env ⟨1, by omega⟩).2) =
               ((env ⟨1, by omega⟩).1 && (env ⟨0, by omega⟩).1, (env ⟨1, by omega⟩).2 && (env ⟨0, by omega⟩).2)
        rw [h0, h1]
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
      | ⟨2, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        change ((env ⟨0, by omega⟩).1 && (env ⟨0, by omega⟩).1, (env ⟨0, by omega⟩).2 && (env ⟨0, by omega⟩).2) =
               env ⟨0, by omega⟩
        rw [h0]
        cases a1 <;> cases a2 <;> rfl
      | ⟨3, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        rcases h1 : (env ⟨1, by omega⟩ : Bool × Bool) with ⟨b1, b2⟩
        rcases h2 : (env ⟨2, by omega⟩ : Bool × Bool) with ⟨c1, c2⟩
        change (((env ⟨0, by omega⟩).1 || (env ⟨1, by omega⟩).1) || (env ⟨2, by omega⟩).1,
                ((env ⟨0, by omega⟩).2 || (env ⟨1, by omega⟩).2) || (env ⟨2, by omega⟩).2) =
               ((env ⟨0, by omega⟩).1 || ((env ⟨1, by omega⟩).1 || (env ⟨2, by omega⟩).1),
                (env ⟨0, by omega⟩).2 || ((env ⟨1, by omega⟩).2 || (env ⟨2, by omega⟩).2))
        rw [h0, h1, h2]
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
      | ⟨4, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        rcases h1 : (env ⟨1, by omega⟩ : Bool × Bool) with ⟨b1, b2⟩
        change ((env ⟨0, by omega⟩).1 || (env ⟨1, by omega⟩).1, (env ⟨0, by omega⟩).2 || (env ⟨1, by omega⟩).2) =
               ((env ⟨1, by omega⟩).1 || (env ⟨0, by omega⟩).1, (env ⟨1, by omega⟩).2 || (env ⟨0, by omega⟩).2)
        rw [h0, h1]
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
      | ⟨5, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        change ((env ⟨0, by omega⟩).1 || (env ⟨0, by omega⟩).1, (env ⟨0, by omega⟩).2 || (env ⟨0, by omega⟩).2) =
               env ⟨0, by omega⟩
        rw [h0]
        cases a1 <;> cases a2 <;> rfl
      | ⟨6, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        rcases h1 : (env ⟨1, by omega⟩ : Bool × Bool) with ⟨b1, b2⟩
        change ((env ⟨0, by omega⟩).1 && ((env ⟨0, by omega⟩).1 || (env ⟨1, by omega⟩).1),
                (env ⟨0, by omega⟩).2 && ((env ⟨0, by omega⟩).2 || (env ⟨1, by omega⟩).2)) =
               env ⟨0, by omega⟩
        rw [h0, h1]
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
      | ⟨7, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        rcases h1 : (env ⟨1, by omega⟩ : Bool × Bool) with ⟨b1, b2⟩
        change ((env ⟨0, by omega⟩).1 || ((env ⟨0, by omega⟩).1 && (env ⟨1, by omega⟩).1),
                (env ⟨0, by omega⟩).2 || ((env ⟨0, by omega⟩).2 && (env ⟨1, by omega⟩).2)) =
               env ⟨0, by omega⟩
        rw [h0, h1]
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
      | ⟨8, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        rcases h1 : (env ⟨1, by omega⟩ : Bool × Bool) with ⟨b1, b2⟩
        rcases h2 : (env ⟨2, by omega⟩ : Bool × Bool) with ⟨c1, c2⟩
        change ((env ⟨0, by omega⟩).1 && ((env ⟨1, by omega⟩).1 || (env ⟨2, by omega⟩).1),
                (env ⟨0, by omega⟩).2 && ((env ⟨1, by omega⟩).2 || (env ⟨2, by omega⟩).2)) =
               (((env ⟨0, by omega⟩).1 && (env ⟨1, by omega⟩).1) || ((env ⟨0, by omega⟩).1 && (env ⟨2, by omega⟩).1),
                ((env ⟨0, by omega⟩).2 && (env ⟨1, by omega⟩).2) || ((env ⟨0, by omega⟩).2 && (env ⟨2, by omega⟩).2))
        rw [h0, h1, h2]
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
      | ⟨9, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        change ((env ⟨0, by omega⟩).1 && true, (env ⟨0, by omega⟩).2 && true) = env ⟨0, by omega⟩
        rw [h0]
        cases a1 <;> cases a2 <;> rfl
      | ⟨10, _⟩ =>
        dsimp only [bdlEqs, boolSq] at env
        rcases h0 : (env ⟨0, by omega⟩ : Bool × Bool) with ⟨a1, a2⟩
        change ((env ⟨0, by omega⟩).1 || false, (env ⟨0, by omega⟩).2 || false) = env ⟨0, by omega⟩
        rw [h0]
        cases a1 <;> cases a2 <;> rfl
    have hbool_ba : NearSubvariety bdlVariety boolSpec boolSq := by
      refine ⟨hbool_bdl, ?_⟩
      intro xs
      rcases hxs : (xs ⟨0, by omega⟩ : Bool × Bool) with ⟨a, b⟩
      refine ⟨((!a, !b) : Bool × Bool), ?_⟩
      intro i
      match i with
      | ⟨0, _⟩ =>
        change ((xs ⟨0, by omega⟩).1 && !a, (xs ⟨0, by omega⟩).2 && !b) = (false, false)
        rw [hxs]
        cases a <;> cases b <;> rfl
      | ⟨1, _⟩ =>
        change ((xs ⟨0, by omega⟩).1 || !a, (xs ⟨0, by omega⟩).2 || !b) = (true, true)
        rw [hxs]
        cases a <;> cases b <;> rfl
    have hsub : IsSubAlg chain3 boolSq := by
      refine ⟨⟨embedChain3, ?_⟩, ?_⟩
      · intro op v
        cases op with
        | meet =>
          dsimp only [chain3, boolSq]
          match v ⟨0, Nat.zero_lt_two⟩, v ⟨1, Nat.one_lt_two⟩ with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
          | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
          | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
        | join =>
          dsimp only [chain3, boolSq]
          match v ⟨0, Nat.zero_lt_two⟩, v ⟨1, Nat.one_lt_two⟩ with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
          | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
          | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
        | bot => rfl
        | top => rfl
      · intro a b hab
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩
        | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
          cases hab
    have hchain_ba : NearSubvariety bdlVariety boolSpec chain3 :=
      hS chain3 boolSq hbool_ba hsub
    rcases hchain_ba.2 (fun _ => (⟨1, by decide⟩ : Fin 3)) with ⟨y, hy⟩
    have h0 : (if (⟨1, by decide⟩ : Fin 3) ≤ y then (⟨1, by decide⟩ : Fin 3) else y) = ⟨0, by decide⟩ :=
      hy ⟨0, by omega⟩
    have h1 : (if (⟨1, by decide⟩ : Fin 3) ≤ y then y else (⟨1, by decide⟩ : Fin 3)) = ⟨2, by decide⟩ :=
      hy ⟨1, by omega⟩
    match y with
    | ⟨0, _⟩ => cases h1
    | ⟨1, _⟩ => cases h0
    | ⟨2, _⟩ => cases h0

private theorem main_proved : type_of% @OMA.S_mo_397092.main :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA.P_mo_397092

theorem OMA.solution : type_of% @OMA.S_mo_397092.main :=
  OMA.P_mo_397092.main_proved
