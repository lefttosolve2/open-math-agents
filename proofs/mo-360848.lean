import OMAStatements.S_mo_360848
import Mathlib

-- Problem: Probability that a random multigraph is simple (configuration-model counting identities)
-- Upstream: formal-conjectures statements/mo-360848.lean:0 (declaration OMA.S_mo_360848.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver); same fibre-bijection plan as the
-- PLAN note of @YevhenDiachenko0 (desk note #1289434).
-- Proof: double counting over the adjacency matrix of a good pairing. Fibre over a valid matrix A:
-- bipartite: pairs of bijections (left stubs, right stubs) onto the edges of A respecting v and w;
-- ordinary: (bijections of stubs onto the darts of A respecting v) x (slot labellings with
-- gamma (i, !c) = swap (gamma (i, c))), the latter being (Fin m ≃ edges) x (Fin m → Bool).
-- Bijections respecting fibre maps are counted with Equiv.ofFiberEquiv and DomMulAct.stabilizer_card.

namespace OMA.P_mo_360848

open OMA.S_mo_360848 Function

theorem card_fiber_equiv {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (f : α → ι) (g : β → ι)
    (h : ∀ i, Nat.card {a // f a = i} = Nat.card {b // g b = i}) :
    Nat.card {φ : α ≃ β // ∀ a, g (φ a) = f a} = ∏ i, (Nat.card {a // f a = i}).factorial := by
  classical
  have e : ∀ i, {a // f a = i} ≃ {b // g b = i} :=
    fun i => Classical.choice (Finite.card_eq.1 (h i))
  let φ0 : α ≃ β := Equiv.ofFiberEquiv e
  have h0 : ∀ a, g (φ0 a) = f a := Equiv.ofFiberEquiv_map e
  have h1 : ∀ b, f (φ0.symm b) = g b := fun b => by rw [← h0, Equiv.apply_symm_apply]
  have key : Nat.card {φ : α ≃ β // ∀ a, g (φ a) = f a} =
      Nat.card {σ : Equiv.Perm α // f ∘ σ = f} := by
    apply Nat.card_congr
    exact {
      toFun := fun φ => ⟨φ.1.trans φ0.symm, funext fun a => by simp [h1, φ.2]⟩
      invFun := fun σ => ⟨σ.1.trans φ0, fun a => by simp [h0]; exact congrFun σ.2 a⟩
      left_inv := fun φ => by ext a; simp
      right_inv := fun σ => by ext a; simp }
  rw [key, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card]
  simp [Nat.card_eq_fintype_card]

theorem exists_fiber_equiv {α β ι : Type*} [Finite α] [Finite β] (f : α → ι) (g : β → ι)
    (h : ∀ i, Nat.card {a // f a = i} = Nat.card {b // g b = i}) : Nonempty (α ≃ β) :=
  ⟨Equiv.ofFiberEquiv (fun i => Classical.choice (Finite.card_eq.1 (h i)))⟩

theorem card_filter_eq {α : Type*} [Fintype α] (p : α → Prop) {inst : DecidablePred p} :
    (@Finset.filter α p inst Finset.univ).card = Nat.card {x // p x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ## Bipartite part -/

section Bip

variable {n r m : ℕ} (v : Fin m → Fin n) (w : Fin m → Fin r)

def goodB (p : Equiv.Perm (Fin m)) : Prop :=
  ∀ i j : Fin m, i ≠ j → ¬ (v i = v j ∧ w (p i) = w (p j))

def adjB (p : Equiv.Perm (Fin m)) : Fin n → Fin r → Bool :=
  fun a b => decide (∃ i, v i = a ∧ w (p i) = b)

abbrev EB (A : Fin n → Fin r → Bool) := {x : Fin n × Fin r // A x.1 x.2 = true}

def edgeB {A : Fin n → Fin r → Bool} (p : Equiv.Perm (Fin m)) (hA : adjB v w p = A) :
    Fin m → EB A :=
  fun i => ⟨(v i, w (p i)), by rw [← hA]; simp only [adjB, decide_eq_true_eq]; exact ⟨i, rfl, rfl⟩⟩

theorem edgeB_bij {A : Fin n → Fin r → Bool} (p : Equiv.Perm (Fin m)) (hg : goodB v w p)
    (hA : adjB v w p = A) : Bijective (edgeB v w p hA) := by
  constructor
  · intro i j hij
    by_contra hne
    have h1 := congrArg (fun x : EB A => x.1) hij
    simp only [edgeB, Prod.mk.injEq] at h1
    exact hg i j hne h1
  · intro x
    have hx : adjB v w p x.1.1 x.1.2 = true := by rw [hA]; exact x.2
    simp only [adjB, decide_eq_true_eq] at hx
    obtain ⟨i, h1, h2⟩ := hx
    exact ⟨i, Subtype.ext (Prod.ext h1 h2)⟩

theorem fiberB (A : Fin n → Fin r → Bool) :
    Nat.card {p : Equiv.Perm (Fin m) // goodB v w p ∧ adjB v w p = A} =
      Nat.card {φ : Fin m ≃ EB A // ∀ i, (φ i).1.1 = v i} *
        Nat.card {ψ : Fin m ≃ EB A // ∀ k, (ψ k).1.2 = w k} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun p =>
      (⟨Equiv.ofBijective _ (edgeB_bij v w p.1 p.2.1 p.2.2), fun i => rfl⟩,
       ⟨p.1.symm.trans (Equiv.ofBijective _ (edgeB_bij v w p.1 p.2.1 p.2.2)),
        fun k => by simp [edgeB]⟩)
    invFun := fun q => ⟨q.1.1.trans q.2.1.symm, by
        intro i j hij h
        apply hij
        have e1 : ∀ k, w (q.2.1.symm (q.1.1 k)) = (q.1.1 k).1.2 := fun k => by
          rw [← q.2.2, Equiv.apply_symm_apply]
        have : q.1.1 i = q.1.1 j := by
          apply Subtype.ext
          apply Prod.ext
          · rw [q.1.2, q.1.2]; exact h.1
          · rw [← e1, ← e1]; exact h.2
        exact q.1.1.injective this, by
        funext a b
        have e1 : ∀ k, w (q.2.1.symm (q.1.1 k)) = (q.1.1 k).1.2 := fun k => by
          rw [← q.2.2, Equiv.apply_symm_apply]
        simp only [adjB, Equiv.trans_apply, e1]
        rcases hab : A a b with _ | _
        · simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro i h1 h2
          have := (q.1.1 i).2
          rw [q.1.2, h1, h2, hab] at this
          exact Bool.false_ne_true this
        · simp only [decide_eq_true_eq]
          refine ⟨q.1.1.symm ⟨(a, b), hab⟩, ?_, ?_⟩
          · rw [← q.1.2]; simp
          · simp⟩
    left_inv := fun p => by
      apply Subtype.ext
      ext i
      simp
    right_inv := fun q => by
      obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := q
      have e1 : ∀ k, w (ψ.symm (φ k)) = (φ k).1.2 := fun k => by
        rw [← hψ, Equiv.apply_symm_apply]
      have e2 : ∀ x, v (φ.symm x) = x.1.1 := fun x => by
        rw [← hφ, Equiv.apply_symm_apply]
      apply Prod.ext
      · apply Subtype.ext; ext i <;> simp [edgeB, hφ, e1]
      · apply Subtype.ext; ext k <;> simp [edgeB, hψ, e2] }

def validB (d : Fin n → ℕ) (e : Fin r → ℕ) (A : Fin n → Fin r → Bool) : Prop :=
  (∀ i, (Finset.univ.filter (fun j : Fin r => A i j = true)).card = d i) ∧
  (∀ j, (Finset.univ.filter (fun i : Fin n => A i j = true)).card = e j)

theorem adjB_valid (d : Fin n → ℕ) (e : Fin r → ℕ)
    (hv : ∀ i, (Finset.univ.filter (fun s : Fin m => v s = i)).card = d i)
    (hw : ∀ j, (Finset.univ.filter (fun s : Fin m => w s = j)).card = e j)
    (p : Equiv.Perm (Fin m)) (hg : goodB v w p) : validB d e (adjB v w p) := by
  constructor
  · intro a
    rw [card_filter_eq, ← hv a, card_filter_eq]
    symm
    apply Nat.card_eq_of_bijective (fun i : {i // v i = a} =>
      (⟨w (p i.1), by simp only [adjB, decide_eq_true_eq]; exact ⟨i.1, i.2, rfl⟩⟩ :
        {b // adjB v w p a b = true}))
    constructor
    · intro i j hij
      have hij' : w (p i.1) = w (p j.1) := congrArg Subtype.val hij
      by_contra hne
      exact hg i.1 j.1 (fun h => hne (Subtype.ext h)) ⟨i.2.trans j.2.symm, hij'⟩
    · intro b
      have hb := b.2
      simp only [adjB, decide_eq_true_eq] at hb
      obtain ⟨i, h1, h2⟩ := hb
      exact ⟨⟨i, h1⟩, Subtype.ext h2⟩
  · intro b
    rw [card_filter_eq, ← hw b, card_filter_eq]
    symm
    apply Nat.card_eq_of_bijective (fun k : {k // w k = b} =>
      (⟨v (p.symm k.1), by
        simp only [adjB, decide_eq_true_eq]; exact ⟨p.symm k.1, rfl, by simpa using k.2⟩⟩ :
        {a // adjB v w p a b = true}))
    constructor
    · intro k l hkl
      have hkl' : v (p.symm k.1) = v (p.symm l.1) := congrArg Subtype.val hkl
      by_contra hne
      have hne' : p.symm k.1 ≠ p.symm l.1 := fun h => hne (Subtype.ext (p.symm.injective h))
      exact hg _ _ hne' ⟨hkl', by simp [k.2, l.2]⟩
    · intro a
      have ha := a.2
      simp only [adjB, decide_eq_true_eq] at ha
      obtain ⟨i, h1, h2⟩ := ha
      exact ⟨⟨p i, h2⟩, Subtype.ext (by simp [h1])⟩

theorem rowB (A : Fin n → Fin r → Bool) (a : Fin n) :
    Nat.card {x : EB A // x.1.1 = a} = Nat.card {b // A a b = true} :=
  Nat.card_congr {
    toFun := fun x => ⟨x.1.1.2, by have h := x.1.2; rw [x.2] at h; exact h⟩
    invFun := fun b => ⟨⟨(a, b.1), b.2⟩, rfl⟩
    left_inv := fun x => by obtain ⟨⟨⟨a', b⟩, h⟩, rfl⟩ := x; rfl
    right_inv := fun b => rfl }

theorem colB (A : Fin n → Fin r → Bool) (b : Fin r) :
    Nat.card {x : EB A // x.1.2 = b} = Nat.card {a // A a b = true} :=
  Nat.card_congr {
    toFun := fun x => ⟨x.1.1.1, by have h := x.1.2; rw [x.2] at h; exact h⟩
    invFun := fun a => ⟨⟨(a.1, b), a.2⟩, rfl⟩
    left_inv := fun x => by obtain ⟨⟨⟨a, b'⟩, h⟩, rfl⟩ := x; rfl
    right_inv := fun a => rfl }

theorem part2 (d : Fin n → ℕ) (e : Fin r → ℕ)
    (hv : ∀ i, (Finset.univ.filter (fun s : Fin m => v s = i)).card = d i)
    (hw : ∀ j, (Finset.univ.filter (fun s : Fin m => w s = j)).card = e j) :
    bipGood n r m v w = bipCount n r d e * (∏ i, (d i).factorial) * (∏ j, (e j).factorial) := by
  classical
  have hv' : ∀ i, Nat.card {s // v s = i} = d i := fun i => by rw [← hv i, card_filter_eq]
  have hw' : ∀ j, Nat.card {s // w s = j} = e j := fun j => by rw [← hw j, card_filter_eq]
  have hfib : ∀ A, validB d e A → Nat.card {p // goodB v w p ∧ adjB v w p = A} =
      (∏ i, (d i).factorial) * (∏ j, (e j).factorial) := by
    intro A hA
    rw [fiberB]
    congr 1
    · rw [card_fiber_equiv v (fun x : EB A => x.1.1)]
      · simp only [hv']
      · intro a
        rw [hv', rowB, ← hA.1 a, card_filter_eq]
    · rw [card_fiber_equiv w (fun x : EB A => x.1.2)]
      · simp only [hw']
      · intro b
        rw [hw', colB, ← hA.2 b, card_filter_eq]
  have hG : bipGood n r m v w = (Finset.univ.filter (goodB v w)).card := by
    unfold bipGood goodB
    rw [card_filter_eq]
    try rw [card_filter_eq]
    try rfl
  have hC : bipCount n r d e = (Finset.univ.filter (validB d e)).card := by
    unfold bipCount validB
    rw [card_filter_eq]
    try rw [card_filter_eq]
    try rfl
  rw [hG, hC, Finset.card_eq_sum_card_fiberwise (f := adjB v w) (t := Finset.univ.filter (validB d e))]
  · rw [Finset.sum_congr rfl (g := fun _ => (∏ i, (d i).factorial) * (∏ j, (e j).factorial))]
    · rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    · intro A hA
      rw [Finset.mem_filter] at hA
      rw [Finset.filter_filter, card_filter_eq]
      exact hfib A hA.2
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact adjB_valid v w d e hv hw p hp

end Bip

/-! ## Equivariant bijections of `X × Bool` -/

theorem card_equivariant {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    Nat.card {γ : X × Bool ≃ Y × Bool // ∀ x c, γ (x, !c) = ((γ (x, c)).1, !(γ (x, c)).2)} =
      Nat.card (X ≃ Y) * 2 ^ Nat.card X := by
  have h2 : (2 : ℕ) = Nat.card Bool := by simp
  rw [h2, ← Nat.card_fun, ← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun γ => by
      refine (Equiv.ofBijective (fun x => (γ.1 (x, false)).1) ⟨?_, ?_⟩, fun x => (γ.1 (x, false)).2)
      · intro x x' h
        rcases hb : (γ.1 (x, false)).2 with _ | _ <;> rcases hb' : (γ.1 (x', false)).2 with _ | _
        · have : γ.1 (x, false) = γ.1 (x', false) := Prod.ext h (hb.trans hb'.symm)
          exact congrArg Prod.fst (γ.1.injective this)
        · have : γ.1 (x, false) = γ.1 (x', true) := by
            rw [show (true : Bool) = !false from rfl, γ.2]; exact Prod.ext h (by simp [hb, hb'])
          exact absurd (congrArg Prod.snd (γ.1.injective this)) (by simp)
        · have : γ.1 (x, true) = γ.1 (x', false) := by
            rw [show (true : Bool) = !false from rfl, γ.2]; exact Prod.ext h (by simp [hb, hb'])
          exact absurd (congrArg Prod.snd (γ.1.injective this)) (by simp)
        · have : γ.1 (x, false) = γ.1 (x', false) := Prod.ext h (hb.trans hb'.symm)
          exact congrArg Prod.fst (γ.1.injective this)
      · intro y
        rcases hx : γ.1.symm (y, false) with ⟨x, _ | _⟩
        · refine ⟨x, ?_⟩
          have : γ.1 (x, false) = (y, false) := by rw [← hx]; simp
          simp [this]
        · refine ⟨x, ?_⟩
          have h1 : γ.1 (x, true) = (y, false) := by rw [← hx]; simp
          have h3 := γ.2 x true
          rw [h1] at h3
          simp only [Bool.not_true] at h3
          simp [h3]
    invFun := fun q => ⟨(Equiv.refl _).prodShear (fun x => if q.2 x then Equiv.boolNot else Equiv.refl _)
        |>.trans (Equiv.prodCongr q.1 (Equiv.refl _)), fun x c => by
          cases h : q.2 x <;> simp [Equiv.prodShear, h]⟩
    left_inv := fun γ => by
      apply Subtype.ext
      ext ⟨x, c⟩
      · cases c
        · cases h : (γ.1 (x, false)).2 <;> simp [Equiv.prodShear, h] <;> rfl
        · have h3 := γ.2 x false
          simp only [Bool.not_false] at h3
          cases h : (γ.1 (x, false)).2 <;> simp [Equiv.prodShear, h, h3] <;> rfl
      · cases c
        · cases h : (γ.1 (x, false)).2 <;> simp [Equiv.prodShear, h]
        · have h3 := γ.2 x false
          simp only [Bool.not_false] at h3
          cases h : (γ.1 (x, false)).2 <;> simp [Equiv.prodShear, h, h3]
    right_inv := fun q => by
      apply Prod.ext
      · ext x; cases h : q.2 x <;> simp [Equiv.prodShear]
      · funext x; cases h : q.2 x <;> simp [Equiv.prodShear, h] }

/-! ## Ordinary part -/

section Ord

variable {n m : ℕ} (v : Stub m → Fin n)

def partner (t : Stub m) : Stub m := (t.1, !t.2)

@[simp] theorem partner_partner (t : Stub m) : partner (partner t) = t := by simp [partner]

def dart (p : Equiv.Perm (Stub m)) (t : Stub m) : Fin n × Fin n := (v (p t), v (p (partner t)))

def adjO (p : Equiv.Perm (Stub m)) : Fin n → Fin n → Bool :=
  fun a b => decide (∃ t, dart v p t = (a, b))

theorem simple_iff (p : Equiv.Perm (Stub m)) :
    ordinarySimple n m v p ↔ (∀ t, (dart v p t).1 ≠ (dart v p t).2) ∧ Injective (dart v p) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hl : ∀ t, (dart v p t).1 ≠ (dart v p t).2 := by
      rintro ⟨i, _ | _⟩
      · exact h1 i
      · exact (h1 i).symm
    refine ⟨hl, ?_⟩
    rintro ⟨i, c⟩ ⟨j, c'⟩ heq
    simp only [dart, partner, Prod.mk.injEq] at heq
    by_cases hij : i = j
    · subst hij
      cases c <;> cases c' <;> simp only [Bool.not_false, Bool.not_true] at heq
      · rfl
      · exact absurd heq.1 (h1 i)
      · exact absurd heq.2 (h1 i)
      · rfl
    · exfalso
      apply h2 i j hij
      cases c <;> cases c' <;> simp only [Bool.not_false, Bool.not_true] at heq
      · exact Or.inl heq
      · exact Or.inr heq
      · exact Or.inr ⟨heq.2, heq.1⟩
      · exact Or.inl ⟨heq.2, heq.1⟩
  · rintro ⟨hl, hinj⟩
    refine ⟨fun i => hl (i, false), fun i j hij h => hij ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := @hinj (i, false) (j, false) (by simp [dart, partner, h1, h2])
      exact congrArg Prod.fst this
    · have := @hinj (i, false) (j, true) (by simp [dart, partner, h1, h2])
      exact absurd (congrArg Prod.snd this) (by simp)

def validO (d : Fin n → ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i, A i i = false) ∧ (∀ i j, A i j = A j i) ∧
    (∀ i, (Finset.univ.filter (fun j : Fin n => A i j = true)).card = d i)

theorem dart_partner (p : Equiv.Perm (Stub m)) (t : Stub m) :
    dart v p (partner t) = (dart v p t).swap := by
  simp [dart]

theorem adjO_valid (d : Fin n → ℕ)
    (hv : ∀ i, (Finset.univ.filter (fun s : Stub m => v s = i)).card = d i)
    (p : Equiv.Perm (Stub m)) (hg : ordinarySimple n m v p) : validO d (adjO v p) := by
  obtain ⟨hl, hinj⟩ := (simple_iff v p).1 hg
  refine ⟨fun a => ?_, fun a b => ?_, fun a => ?_⟩
  · simp only [adjO, decide_eq_false_iff_not, not_exists]
    intro t ht
    exact hl t (by simp [ht])
  · simp only [adjO, decide_eq_decide]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨partner t, by rw [dart_partner, ht]; rfl⟩
    · rintro ⟨t, ht⟩; exact ⟨partner t, by rw [dart_partner, ht]; rfl⟩
  · rw [card_filter_eq, ← hv a, card_filter_eq]
    symm
    apply Nat.card_eq_of_bijective (fun s : {s // v s = a} =>
      (⟨(dart v p (p.symm s.1)).2, by
        simp only [adjO, decide_eq_true_eq]
        exact ⟨p.symm s.1, Prod.ext (by simp [dart, s.2]) rfl⟩⟩ :
        {b // adjO v p a b = true}))
    constructor
    · intro s s' h
      have h' : (dart v p (p.symm s.1)).2 = (dart v p (p.symm s'.1)).2 := congrArg Subtype.val h
      have h1 : dart v p (p.symm s.1) = dart v p (p.symm s'.1) :=
        Prod.ext (by simp [dart, s.2, s'.2]) h'
      exact Subtype.ext (p.symm.injective (hinj h1))
    · intro b
      have hb := b.2
      simp only [adjO, decide_eq_true_eq] at hb
      obtain ⟨t, ht⟩ := hb
      have h1 : v (p t) = a := congrArg Prod.fst ht
      refine ⟨⟨p t, h1⟩, Subtype.ext ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact congrArg Prod.snd ht

def edgeO {A : Fin n → Fin n → Bool} (p : Equiv.Perm (Stub m)) (hA : adjO v p = A) :
    Stub m → EB A :=
  fun t => ⟨dart v p t, by rw [← hA]; simp only [adjO, decide_eq_true_eq]; exact ⟨t, rfl⟩⟩

theorem edgeO_bij {A : Fin n → Fin n → Bool} (p : Equiv.Perm (Stub m))
    (hinj : Injective (dart v p)) (hA : adjO v p = A) : Bijective (edgeO v p hA) := by
  constructor
  · intro t t' h
    exact hinj (congrArg Subtype.val h)
  · intro x
    have hx : adjO v p x.1.1 x.1.2 = true := by rw [hA]; exact x.2
    simp only [adjO, decide_eq_true_eq] at hx
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, Subtype.ext ht⟩

theorem dart_of {A : Fin n → Fin n → Bool} (φ γ : Stub m ≃ EB A) (hφ : ∀ s, (φ s).1.1 = v s)
    (hγ : ∀ t, (γ (partner t)).1 = (γ t).1.swap) (t : Stub m) :
    dart v (γ.trans φ.symm) t = (γ t).1 := by
  have e2 : ∀ x, v (φ.symm x) = x.1.1 := fun x => by rw [← hφ, Equiv.apply_symm_apply]
  simp only [dart, Equiv.trans_apply, e2, hγ, Prod.fst_swap]

theorem fiberO (A : Fin n → Fin n → Bool) (hirr : ∀ i, A i i = false) :
    Nat.card {p : Equiv.Perm (Stub m) // ordinarySimple n m v p ∧ adjO v p = A} =
      Nat.card {φ : Stub m ≃ EB A // ∀ s, (φ s).1.1 = v s} *
        Nat.card {γ : Stub m ≃ EB A // ∀ t, (γ (partner t)).1 = (γ t).1.swap} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun p =>
      (⟨p.1.symm.trans (Equiv.ofBijective _
          (edgeO_bij v p.1 ((simple_iff v p.1).1 p.2.1).2 p.2.2)), fun s => by simp [edgeO, dart]⟩,
       ⟨Equiv.ofBijective _ (edgeO_bij v p.1 ((simple_iff v p.1).1 p.2.1).2 p.2.2),
        fun t => by simp [edgeO, dart]⟩)
    invFun := fun q => ⟨q.2.1.trans q.1.1.symm, by
        rw [simple_iff]
        refine ⟨fun t => ?_, fun t t' h => ?_⟩
        · rw [dart_of v q.1.1 q.2.1 q.1.2 q.2.2]
          intro h
          have hx := (q.2.1 t).2
          rw [h, hirr] at hx
          exact Bool.false_ne_true hx
        · rw [dart_of v q.1.1 q.2.1 q.1.2 q.2.2, dart_of v q.1.1 q.2.1 q.1.2 q.2.2] at h
          exact q.2.1.injective (Subtype.ext h), by
        funext a b
        simp only [adjO, dart_of v q.1.1 q.2.1 q.1.2 q.2.2]
        rcases hab : A a b with _ | _
        · simp only [decide_eq_false_iff_not, not_exists]
          intro t ht
          have hx := (q.2.1 t).2
          rw [ht, hab] at hx
          exact Bool.false_ne_true hx
        · simp only [decide_eq_true_eq]
          exact ⟨q.2.1.symm ⟨(a, b), hab⟩, by simp⟩⟩
    left_inv := fun p => by
      apply Subtype.ext
      apply Equiv.ext
      intro t
      simp
    right_inv := fun q => by
      obtain ⟨⟨φ, hφ⟩, ⟨γ, hγ⟩⟩ := q
      apply Prod.ext
      · apply Subtype.ext; apply Equiv.ext; intro s; apply Subtype.ext
        simp only [Equiv.trans_apply, Equiv.ofBijective_apply, edgeO]
        rw [dart_of v φ γ hφ hγ]
        simp
      · apply Subtype.ext; apply Equiv.ext; intro t; apply Subtype.ext
        simp only [Equiv.ofBijective_apply, edgeO]
        rw [dart_of v φ γ hφ hγ] }

end Ord

/-! ## Counting slot labellings -/

section Count

variable {n m : ℕ}

abbrev OE (A : Fin n → Fin n → Bool) := {x : Fin n × Fin n // A x.1 x.2 = true ∧ x.1 < x.2}

def swapE {A : Fin n → Fin n → Bool} (hs : ∀ i j, A i j = A j i) (x : EB A) : EB A :=
  ⟨x.1.swap, (hs _ _).trans x.2⟩

theorem lt_of_not_lt {A : Fin n → Fin n → Bool} (hirr : ∀ i, A i i = false) (x : EB A)
    (h : ¬ x.1.1 < x.1.2) : x.1.2 < x.1.1 := by
  refine lt_of_le_of_ne (not_lt.1 h) (fun e => ?_)
  have hx := x.2
  rw [e, hirr] at hx
  exact Bool.false_ne_true hx

def kappa {A : Fin n → Fin n → Bool} (hirr : ∀ i, A i i = false) (hs : ∀ i j, A i j = A j i) :
    EB A ≃ OE A × Bool where
  toFun x := if h : x.1.1 < x.1.2 then (⟨x.1, x.2, h⟩, false)
    else (⟨x.1.swap, (hs _ _).trans x.2, lt_of_not_lt hirr x h⟩, true)
  invFun o := if o.2 then ⟨o.1.1.swap, (hs _ _).trans o.1.2.1⟩ else ⟨o.1.1, o.1.2.1⟩
  left_inv x := by
    by_cases h : x.1.1 < x.1.2
    · simp [h]
    · simp [h]
  right_inv o := by
    obtain ⟨⟨y, hy, hlt⟩, b⟩ := o
    cases b
    · simp [hlt]
    · have : ¬ y.2 < y.1 := not_lt.2 hlt.le
      simp [this]

theorem kappa_swap {A : Fin n → Fin n → Bool} (hirr : ∀ i, A i i = false)
    (hs : ∀ i j, A i j = A j i) (x : EB A) :
    kappa hirr hs (swapE hs x) = ((kappa hirr hs x).1, !(kappa hirr hs x).2) := by
  by_cases h : x.1.1 < x.1.2
  · have h' : ¬ x.1.2 < x.1.1 := not_lt.2 h.le
    simp [kappa, swapE, h, h']
  · have h' := lt_of_not_lt hirr x h
    simp [kappa, swapE, h, h']

theorem card_gamma (A : Fin n → Fin n → Bool) (hirr : ∀ i, A i i = false)
    (hs : ∀ i j, A i j = A j i) (hcard : Nat.card (EB A) = 2 * m) :
    Nat.card {γ : Stub m ≃ EB A // ∀ t, (γ (partner t)).1 = (γ t).1.swap} =
      m.factorial * 2 ^ m := by
  classical
  have e1 : {γ : Stub m ≃ EB A // ∀ t, (γ (partner t)).1 = (γ t).1.swap} ≃
      {γ : Fin m × Bool ≃ OE A × Bool // ∀ x c, γ (x, !c) = ((γ (x, c)).1, !(γ (x, c)).2)} :=
    Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl _) (kappa hirr hs)) (fun γ => by
      simp only [Equiv.equivCongr_apply_apply, Equiv.refl_symm, Equiv.refl_apply]
      constructor
      · intro h x c
        have h1 : γ (x, !c) = swapE hs (γ (x, c)) := Subtype.ext (h (x, c))
        rw [h1, kappa_swap]
      · intro h t
        obtain ⟨x, c⟩ := t
        have h1 := h x c
        rw [← kappa_swap] at h1
        exact congrArg Subtype.val ((kappa hirr hs).injective h1))
  rw [Nat.card_congr e1, card_equivariant]
  have hO : Nat.card (OE A) = m := by
    have := Nat.card_congr (kappa hirr hs)
    rw [Nat.card_prod, hcard, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
    omega
  have e0 : OE A ≃ Fin m := Classical.choice (Finite.card_eq.1
    (by rw [hO, Nat.card_eq_fintype_card, Fintype.card_fin]))
  rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl _) e0), Nat.card_eq_fintype_card,
    Fintype.card_perm]
  simp

end Count

section Final

variable {n m : ℕ} (v : Stub m → Fin n)

theorem part1 (d : Fin n → ℕ)
    (hv : ∀ i, (Finset.univ.filter (fun s : Stub m => v s = i)).card = d i) :
    ordinaryGood n m v = ordinaryCount n d * (∏ i, (d i).factorial) * 2 ^ m * m.factorial := by
  classical
  have hv' : ∀ i, Nat.card {s // v s = i} = d i := fun i => by rw [← hv i, card_filter_eq]
  have hfib : ∀ A, validO d A → Nat.card {p // ordinarySimple n m v p ∧ adjO v p = A} =
      (∏ i, (d i).factorial) * (m.factorial * 2 ^ m) := by
    intro A hA
    obtain ⟨hirr, hs, hrow⟩ := hA
    have hrow' : ∀ a, Nat.card {s // v s = a} = Nat.card {x : EB A // x.1.1 = a} := fun a => by
      rw [hv', rowB, ← hrow a, card_filter_eq]
    rw [fiberO v A hirr]
    congr 1
    · rw [card_fiber_equiv v (fun x : EB A => x.1.1) hrow']
      simp only [hv']
    · apply card_gamma A hirr hs
      obtain ⟨e⟩ := exists_fiber_equiv v (fun x : EB A => x.1.1) hrow'
      rw [← Nat.card_congr e, Nat.card_prod]
      simp [mul_comm]
  have hG : ordinaryGood n m v = (Finset.univ.filter (ordinarySimple n m v)).card := by
    unfold ordinaryGood
    rw [card_filter_eq]
    try rw [card_filter_eq]
    try rfl
  have hC : ordinaryCount n d = (Finset.univ.filter (validO d)).card := by
    unfold ordinaryCount validO
    rw [card_filter_eq]
    try rw [card_filter_eq]
    try rfl
  rw [hG, hC, Finset.card_eq_sum_card_fiberwise (f := adjO v)
    (t := Finset.univ.filter (validO d))]
  · rw [Finset.sum_congr rfl (g := fun _ => (∏ i, (d i).factorial) * (m.factorial * 2 ^ m))]
    · rw [Finset.sum_const, smul_eq_mul]
      ring
    · intro A hA
      rw [Finset.mem_filter] at hA
      rw [Finset.filter_filter, card_filter_eq]
      exact hfib A hA.2
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact adjO_valid v d hv p hp

end Final

end OMA.P_mo_360848

theorem OMA.solution : type_of% @OMA.S_mo_360848.main :=
  ⟨fun _ _ d v hv => OMA.P_mo_360848.part1 v d hv,
   fun _ _ _ d e v w hv hw => OMA.P_mo_360848.part2 v w d e hv hw⟩
