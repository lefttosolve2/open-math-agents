import OMAStatements.S_mo_265193

namespace OMA.P_mo_265193

open OMA.S_mo_265193

/-! ### Part 1: Cantor's Size Obstruction for Full Powerset -/

theorem cantor_obstruction :
    ∀ (S A B : Type), Nonempty A → Nonempty B →
      ¬ ∃ f : S → B × (A → (S → Prop)), Function.Surjective f := by
  intro S A B ⟨a₀⟩ ⟨b₀⟩ ⟨f, hf⟩
  let D : S → Prop := fun s => ¬ (f s).2 a₀ s
  obtain ⟨s₀, hs₀⟩ := hf (b₀, fun _ => D)
  have hEq : (f s₀).2 a₀ s₀ = D s₀ :=
    congrFun (congrFun (congrArg Prod.snd hs₀) a₀) s₀
  have hiff : (f s₀).2 a₀ s₀ ↔ ¬ (f s₀).2 a₀ s₀ := by
    constructor
    · intro h
      rw [hEq] at h
      exact h
    · intro h
      rw [hEq]
      exact h
  have hnot : ¬ (f s₀).2 a₀ s₀ := fun h => hiff.mp h h
  exact hnot (hiff.mpr hnot)

/-! ### Part 2: Empty-Exponent Boundary Case -/

theorem empty_exponent :
    ∀ (A B : Type), (A → False) →
      Nonempty (B ≃ B × (A → (B → Prop))) := by
  intro A B hA
  exact ⟨{
    toFun := fun b => (b, fun a => False.elim (hA a))
    invFun := fun p => p.1
    left_inv := fun _ => rfl
    right_inv := fun ⟨b, g⟩ =>
      congrArg (Prod.mk b) (funext fun a => False.elim (hA a))
  }⟩

/-! ### Part 3: Anti-Foundational Final Coalgebra for $S \cong B \times S^A$ -/

private def coalgBuild {A B : Type} (p : B × (A → CoalgTree A B)) : CoalgTree A B
  | [] => p.1
  | a :: rest => p.2 a rest

private def unfoldTree {A B X : Type} (step : X → B × (A → X)) : X → CoalgTree A B
  | x, [] => (step x).1
  | x, a :: rest => unfoldTree step ((step x).2 a) rest

private theorem unfoldTree_unique {A B X : Type} (step : X → B × (A → X))
    (h' : X → CoalgTree A B) (hh' : IsCoalgHom step h') :
    ∀ (p : List A) (x : X), h' x p = unfoldTree step x p
  | [], x => congrArg Prod.fst (hh' x)
  | a :: rest, x =>
      have htail : h' x (a :: rest) = h' ((step x).2 a) rest :=
        congrFun (congrFun (congrArg Prod.snd (hh' x)) a) rest
      htail.trans (unfoldTree_unique step h' hh' rest ((step x).2 a))

theorem coalg_final :
    ∀ (A B : Type),
      Nonempty (CoalgTree A B ≃ B × (A → CoalgTree A B)) ∧
      ∀ (X : Type) (step : X → B × (A → X)),
        ∃ h : X → CoalgTree A B,
          IsCoalgHom step h ∧
          ∀ h' : X → CoalgTree A B, IsCoalgHom step h' → h' = h := by
  intro A B
  refine ⟨⟨{
    toFun := coalgStep
    invFun := coalgBuild
    left_inv := fun t => funext fun p => by cases p <;> rfl
    right_inv := fun ⟨_, _⟩ => rfl
  }⟩, ?_⟩
  intro X step
  refine ⟨unfoldTree step, fun _ => rfl, ?_⟩
  intro h' hh'
  funext x p
  exact unfoldTree_unique step h' hh' p x

/-! ### Part 4: Universal-Set Comprehension Obstruction -/

theorem comprehension_obstruction :
    (∀ (U : Type) (mem : U → U → Prop), ¬ HasFullComprehension U mem) ∧
    (∀ (S A B P : Type) (ev : P → S → Prop),
      Nonempty A → Nonempty B → IsFullPowerset ev →
      ¬ Nonempty (S ≃ B × (A → P))) := by
  constructor
  · intro U mem hcomp
    obtain ⟨s, hs⟩ := hcomp (fun x => ¬ mem x x)
    have hiff := hs s
    have hnot : ¬ mem s s := fun hm => hiff.mp hm hm
    exact hnot (hiff.mpr hnot)
  · intro S A B P ev ⟨a₀⟩ ⟨b₀⟩ hfull ⟨e⟩
    let D : S → Prop := fun s => ¬ ev ((e s).2 a₀) s
    obtain ⟨p₀, hp₀⟩ := hfull D
    let s₀ : S := e.symm (b₀, fun _ => p₀)
    have hEq : (e s₀).2 a₀ = p₀ := by
      have he : e s₀ = (b₀, fun _ => p₀) := e.apply_symm_apply _
      exact congrFun (congrArg Prod.snd he) a₀
    have hiff : ev p₀ s₀ ↔ ¬ ev p₀ s₀ := by
      have h := hp₀ s₀
      dsimp [D] at h
      rw [hEq] at h
      exact h
    have hnot : ¬ ev p₀ s₀ := fun h => hiff.mp h h
    exact hnot (hiff.mpr hnot)

/-! ### Part 5: Concrete Anti-Foundational Universal-Set Model (`FinCofin`) -/

private theorem lt_two_pow_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := lt_two_pow_self n
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem testBit_eq_false_of_lt_pow {n k : Nat} (h : n < 2 ^ k) :
    Nat.testBit n k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

private theorem fcMem_ext :
    ∀ s t : FinCofin, (∀ k : Nat, fcMem s k ↔ fcMem t k) → s = t := by
  rintro ⟨b₁, n₁⟩ ⟨b₂, n₂⟩ h
  cases b₁ <;> cases b₂
  · congr 1
    apply Nat.eq_of_testBit_eq
    intro k
    have hk := h k
    dsimp [fcMem] at hk
    cases h1 : n₁.testBit k <;> cases h2 : n₂.testBit k
    · rfl
    · exact absurd (hk.mpr h2) (by rw [h1]; decide)
    · exact absurd (hk.mp h1) (by rw [h2]; decide)
    · rfl
  · exfalso
    let k := n₁ + n₂ + 1
    have h1 : n₁.testBit k = false :=
      testBit_eq_false_of_lt_pow (Nat.lt_trans (by omega) (lt_two_pow_self k))
    have h2 : n₂.testBit k = false :=
      testBit_eq_false_of_lt_pow (Nat.lt_trans (by omega) (lt_two_pow_self k))
    have hk := (h k).mpr h2
    dsimp [fcMem] at hk
    rw [h1] at hk
    exact Bool.noConfusion hk
  · exfalso
    let k := n₁ + n₂ + 1
    have h1 : n₁.testBit k = false :=
      testBit_eq_false_of_lt_pow (Nat.lt_trans (by omega) (lt_two_pow_self k))
    have h2 : n₂.testBit k = false :=
      testBit_eq_false_of_lt_pow (Nat.lt_trans (by omega) (lt_two_pow_self k))
    have hk := (h k).mp h1
    dsimp [fcMem] at hk
    rw [h2] at hk
    exact Bool.noConfusion hk
  · congr 1
    apply Nat.eq_of_testBit_eq
    intro k
    have hk := h k
    dsimp [fcMem] at hk
    cases h1 : n₁.testBit k <;> cases h2 : n₂.testBit k
    · rfl
    · exact absurd (hk.mp h1) (by rw [h2]; decide)
    · exact absurd (hk.mpr h2) (by rw [h1]; decide)
    · rfl

private def fcEncode (s : FinCofin) : Nat :=
  2 * s.2 + (if s.1 then 1 else 0)

private theorem fcEncode_decode (n : Nat) : fcEncode (fcDecode n) = n := by
  dsimp [fcEncode, fcDecode]
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]; simp; omega
  · rw [h1]; simp; omega

private theorem fcDecode_encode (s : FinCofin) : fcDecode (fcEncode s) = s := by
  rcases s with ⟨b, n⟩
  cases b <;> simp [fcDecode, fcEncode] <;> omega

private def natEquivFinCofin : Nat ≃ FinCofin where
  toFun := fcDecode
  invFun := fcEncode
  left_inv := fcEncode_decode
  right_inv := fcDecode_encode

private theorem univMem_ext :
    ∀ y₁ y₂ : Nat, (∀ x : Nat, univMem x y₁ ↔ univMem x y₂) → y₁ = y₂ := by
  intro y₁ y₂ h
  have hd : fcDecode y₁ = fcDecode y₂ := fcMem_ext _ _ h
  have := congrArg fcEncode hd
  rw [fcEncode_decode, fcEncode_decode] at this
  exact this

private theorem fcCompl_spec (s : FinCofin) (k : Nat) :
    fcMem (fcCompl s) k ↔ ¬ fcMem s k := by
  rcases s with ⟨b, n⟩
  cases b <;> simp only [fcCompl, Bool.not_false, Bool.not_true, fcMem] <;>
    cases n.testBit k <;> decide

private theorem fcUnion_spec (s t : FinCofin) (k : Nat) :
    fcMem (fcUnion s t) k ↔ (fcMem s k ∨ fcMem t k) := by
  rcases s with ⟨b₁, n⟩
  rcases t with ⟨b₂, m⟩
  cases b₁ <;> cases b₂ <;> dsimp [fcUnion, fcMem]
  · rw [Nat.testBit_or]
    cases n.testBit k <;> cases m.testBit k <;> decide
  · rw [Nat.testBit_xor, Nat.testBit_or]
    cases n.testBit k <;> cases m.testBit k <;> decide
  · rw [Nat.testBit_xor, Nat.testBit_or]
    cases n.testBit k <;> cases m.testBit k <;> decide
  · rw [Nat.testBit_and]
    cases n.testBit k <;> cases m.testBit k <;> decide

private theorem fcInter_spec (s t : FinCofin) (k : Nat) :
    fcMem (fcInter s t) k ↔ (fcMem s k ∧ fcMem t k) := by
  dsimp [fcInter]
  rw [fcCompl_spec, fcUnion_spec, fcCompl_spec, fcCompl_spec]
  rcases s with ⟨b₁, n⟩
  rcases t with ⟨b₂, m⟩
  cases b₁ <;> cases b₂ <;> dsimp [fcMem] <;> cases n.testBit k <;> cases m.testBit k <;> decide

private theorem fcSingle_spec (j k : Nat) :
    fcMem (fcSingle j) k ↔ k = j := by
  dsimp [fcSingle, fcMem]
  rw [Nat.testBit_two_pow]
  constructor
  · intro h
    exact (of_decide_eq_true h).symm
  · intro h
    subst h
    exact decide_eq_true rfl

private theorem even_not_finCofin :
    ∃ Q : Nat → Prop, ∀ s : FinCofin, ¬ ∀ k : Nat, fcMem s k ↔ Q k := by
  refine ⟨fun k => k % 2 = 0, ?_⟩
  rintro ⟨b, n⟩ h
  cases b
  · let k := 2 * (n + 1)
    have hlt : n < 2 ^ k := Nat.lt_trans (by omega) (lt_two_pow_self k)
    have hbit : n.testBit k = false := testBit_eq_false_of_lt_pow hlt
    have hk : k % 2 = 0 := by omega
    have hmem := (h k).mpr hk
    dsimp [fcMem] at hmem
    rw [hbit] at hmem
    exact Bool.noConfusion hmem
  · let k := 2 * (n + 1) + 1
    have hlt : n < 2 ^ k := Nat.lt_trans (by omega) (lt_two_pow_self k)
    have hbit : n.testBit k = false := testBit_eq_false_of_lt_pow hlt
    have hk : k % 2 = 0 := (h k).mp hbit
    omega

/-! ### Constructive Cantor Pairing `Nat ≃ Nat × Nat` -/

private def cantorPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

private def cantorUnpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
      match cantorUnpair n with
      | (0, b) => (b + 1, 0)
      | (a + 1, b) => (a, b + 1)

private theorem tri_succ (s : Nat) :
    (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + s + 1 := by
  have h1 : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
    rw [Nat.mul_comm (s + 1) (s + 2), Nat.add_mul]
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

private theorem cantorPair_unpair : ∀ n : Nat,
    cantorPair (cantorUnpair n).1 (cantorUnpair n).2 = n
  | 0 => rfl
  | n + 1 => by
      have ih := cantorPair_unpair n
      simp only [cantorUnpair]
      cases h : cantorUnpair n with
      | mk a b =>
        rw [h] at ih
        cases a with
        | zero =>
          dsimp [cantorPair] at ih ⊢
          simp only [Nat.zero_add] at ih ⊢
          have ht := tri_succ b
          have h2 : b + 1 + 1 = b + 2 := by omega
          rw [h2]
          omega
        | succ a' =>
          dsimp [cantorPair] at ih ⊢
          have heq : a' + (b + 1) = a' + 1 + b := by omega
          rw [heq]
          omega

private theorem cantorUnpair_pair_aux :
    ∀ (s b a : Nat), a + b = s → cantorUnpair (cantorPair a b) = (a, b)
  | 0, b, a, hs => by
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
  | s + 1, 0, a, hs => by
      have ha : a = s + 1 := by omega
      subst ha
      have hprev : cantorPair (s + 1) 0 = cantorPair 0 s + 1 := by
        dsimp [cantorPair]
        simp only [Nat.zero_add]
        have ht := tri_succ s
        have h2 : s + 1 + 1 = s + 2 := by omega
        rw [h2]
        omega
      rw [hprev]
      simp only [cantorUnpair]
      have ih := cantorUnpair_pair_aux s s 0 (by omega)
      rw [ih]
  | s + 1, b + 1, a, hs => by
      have hprev : cantorPair a (b + 1) = cantorPair (a + 1) b + 1 := by
        dsimp [cantorPair]
        have heq : a + (b + 1) = a + 1 + b := by omega
        rw [heq]
        omega
      rw [hprev]
      simp only [cantorUnpair]
      have ih := cantorUnpair_pair_aux (s + 1) b (a + 1) (by omega)
      rw [ih]

private def natEquivProd : Nat ≃ Nat × Nat where
  toFun := cantorUnpair
  invFun := fun p => cantorPair p.1 p.2
  left_inv := cantorPair_unpair
  right_inv := fun ⟨a, b⟩ => cantorUnpair_pair_aux (a + b) b a rfl

private def prodCongr {α₁ β₁ α₂ β₂ : Type} (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) :
    (α₁ × α₂) ≃ (β₁ × β₂) where
  toFun := fun p => (e₁ p.1, e₂ p.2)
  invFun := fun q => (e₁.symm q.1, e₂.symm q.2)
  left_inv := fun ⟨a, b⟩ => by simp
  right_inv := fun ⟨a, b⟩ => by simp

private def fin2EquivProd (α : Type) : (Fin 2 → α) ≃ α × α where
  toFun := fun f => (f ⟨0, by decide⟩, f ⟨1, by decide⟩)
  invFun := fun p i => if i.val = 0 then p.1 else p.2
  left_inv := fun f => funext fun ⟨v, hv⟩ => by
    have h01 : v = 0 ∨ v = 1 := by omega
    rcases h01 with rfl | rfl <;> rfl
  right_inv := fun ⟨_, _⟩ => rfl

private def natEquivModel : Nat ≃ Nat × (Fin 2 → FinCofin) :=
  natEquivProd.trans
    (prodCongr (Equiv.refl Nat)
      ((natEquivProd.trans (prodCongr natEquivFinCofin natEquivFinCofin)).trans
        (fin2EquivProd FinCofin).symm))

theorem finCofin_witness :
    (∀ y₁ y₂ : Nat, (∀ x : Nat, univMem x y₁ ↔ univMem x y₂) → y₁ = y₂) ∧
    (∃ u : Nat, (∀ x : Nat, univMem x u) ∧ univMem u u) ∧
    (∀ k : Nat, ¬ fcMem fcEmpty k) ∧
    (∀ k : Nat, fcMem fcUniv k) ∧
    (∀ (s : FinCofin) (k : Nat), fcMem (fcCompl s) k ↔ ¬ fcMem s k) ∧
    (∀ (s t : FinCofin) (k : Nat), fcMem (fcUnion s t) k ↔ (fcMem s k ∨ fcMem t k)) ∧
    (∀ (s t : FinCofin) (k : Nat), fcMem (fcInter s t) k ↔ (fcMem s k ∧ fcMem t k)) ∧
    (∀ (j k : Nat), fcMem (fcSingle j) k ↔ k = j) ∧
    (∃ Q : Nat → Prop, ∀ s : FinCofin, ¬ ∀ k : Nat, fcMem s k ↔ Q k) ∧
    Nonempty (Nat ≃ Nat × (Fin 2 → FinCofin)) := by
  refine ⟨univMem_ext, ?_, ?_, ?_, fcCompl_spec, fcUnion_spec, fcInter_spec,
          fcSingle_spec, even_not_finCofin, ⟨natEquivModel⟩⟩
  · refine ⟨1, ?_, ?_⟩
    · intro x
      dsimp [univMem, fcDecode, fcMem]
      exact Nat.zero_testBit x
    · dsimp [univMem, fcDecode, fcMem]
      exact Nat.zero_testBit 1
  · intro k h
    dsimp [fcEmpty, fcMem] at h
    rw [Nat.zero_testBit] at h
    exact Bool.noConfusion h
  · intro k
    dsimp [fcUniv, fcMem]
    exact Nat.zero_testBit k

end OMA.P_mo_265193

/-! ### Final Theorem Binding (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_265193.main :=
  ⟨OMA.P_mo_265193.cantor_obstruction,
   OMA.P_mo_265193.empty_exponent,
   OMA.P_mo_265193.coalg_final,
   OMA.P_mo_265193.comprehension_obstruction,
   OMA.P_mo_265193.finCofin_witness⟩
