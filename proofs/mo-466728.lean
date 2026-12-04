import OMAStatements.S_mo_466728
import Mathlib

-- Problem: Finite approximability of graphs with finitely many automorphisms
-- Upstream: formal-conjectures statements/mo-466728.lean:0 (declaration OMA.S_mo_466728.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
--
-- Proof sketch (valuation functions). Identify F with Fin m. The finite graph has vertices
-- (a, c) with a : Fin m and c : Fin m -> Bool, and (a, c) ~ (b, d) iff a != b and c b != d a.
-- F embeds by a |-> (a, chi a) with chi a b = [b < a and a ~ b]. Each automorphism restricted to
-- F is a partial injection of Fin m; extend it to a permutation sigma and twist the valuations
-- by a symmetric flip function so that (a, chi a) goes to (sigma a, chi (sigma a)) on the domain.

namespace OMA

open Classical

theorem bool4 (x y z w : Bool) (h : xor x y = xor z w) : xor x z = xor y w := by
  revert h
  cases x <;> cases y <;> cases z <;> cases w <;> decide

noncomputable def chi {m : ℕ} (A : SimpleGraph (Fin m)) (a b : Fin m) : Bool :=
  decide (b < a ∧ A.Adj a b)

theorem chi_xor {m : ℕ} (A : SimpleGraph (Fin m)) (a b : Fin m) (h : a ≠ b) :
    xor (chi A a b) (chi A b a) = decide (A.Adj a b) := by
  have hc : A.Adj b a ↔ A.Adj a b := A.adj_comm b a
  rcases lt_trichotomy a b with h1 | h1 | h1
  · simp [chi, h1, not_lt_of_gt h1, hc]
  · exact absurd h1 h
  · simp [chi, h1, not_lt_of_gt h1]

theorem chi_ne {m : ℕ} (A : SimpleGraph (Fin m)) (a b : Fin m) (h : a ≠ b) :
    chi A a b ≠ chi A b a ↔ A.Adj a b := by
  have h1 := chi_xor A a b h
  revert h1
  cases chi A a b <;> cases chi A b a <;> simp

def B (m : ℕ) : SimpleGraph (Fin m × (Fin m → Bool)) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 y.1 ≠ y.2 x.1
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

def theta {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : Fin m → Fin m → Bool)
    (hf : ∀ a b, f a b = f b a) : B m ≃g B m where
  toFun x := (σ x.1, fun y => xor (x.2 (σ.symm y)) (f x.1 (σ.symm y)))
  invFun x := (σ.symm x.1, fun y => xor (x.2 (σ y)) (f (σ.symm x.1) y))
  left_inv := by
    rintro ⟨a, c⟩
    refine Prod.ext (by simp) (funext fun y => ?_)
    simp only [Equiv.symm_apply_apply]
    cases c y <;> cases f a y <;> rfl
  right_inv := by
    rintro ⟨a, c⟩
    refine Prod.ext (by simp) (funext fun y => ?_)
    simp only [Equiv.apply_symm_apply]
    cases c y <;> cases f (σ.symm a) (σ.symm y) <;> rfl
  map_rel_iff' := by
    rintro ⟨a, c⟩ ⟨b, d⟩
    show (σ a ≠ σ b ∧ xor (c (σ.symm (σ b))) (f a (σ.symm (σ b))) ≠
      xor (d (σ.symm (σ a))) (f b (σ.symm (σ a)))) ↔ (a ≠ b ∧ c b ≠ d a)
    simp only [Equiv.symm_apply_apply, σ.injective.ne_iff]
    rw [hf b a]
    cases c b <;> cases d a <;> cases f a b <;> simp

noncomputable def flip {m : ℕ} (A : SimpleGraph (Fin m)) (σ : Equiv.Perm (Fin m))
    (d : Fin m → Prop) (a b : Fin m) : Bool :=
  if d a then xor (chi A a b) (chi A (σ a) (σ b))
  else if d b then xor (chi A b a) (chi A (σ b) (σ a)) else false

theorem flip_symm {m : ℕ} (A : SimpleGraph (Fin m)) (σ : Equiv.Perm (Fin m))
    (d : Fin m → Prop)
    (hadj : ∀ a b, d a → d b → (A.Adj (σ a) (σ b) ↔ A.Adj a b)) (a b : Fin m) :
    flip A σ d a b = flip A σ d b a := by
  by_cases ha : d a <;> by_cases hb : d b <;> simp only [flip, ha, hb, if_true, if_false]
  by_cases hab : a = b
  · subst hab
    rfl
  · have k1 := chi_xor A a b hab
    have k2 := chi_xor A (σ a) (σ b) (σ.injective.ne hab)
    have k3 : decide (A.Adj (σ a) (σ b)) = decide (A.Adj a b) :=
      decide_eq_decide.mpr (hadj a b ha hb)
    exact bool4 _ _ _ _ (k1.trans (k2.trans k3).symm)

theorem exists_perm {V : Type*} (F : Finset V) (φ : Equiv.Perm V) :
    ∃ σ : Equiv.Perm (Fin F.card), ∀ (v : F) (h : φ v ∈ F),
      σ (F.equivFin v) = F.equivFin ⟨φ v, h⟩ := by
  let E : {a : Fin F.card // φ (F.equivFin.symm a : V) ∈ F} ≃
      {b : Fin F.card // φ.symm (F.equivFin.symm b : V) ∈ F} :=
    { toFun := fun a => ⟨F.equivFin ⟨φ (F.equivFin.symm a.1 : V), a.2⟩, by simp⟩
      invFun := fun b => ⟨F.equivFin ⟨φ.symm (F.equivFin.symm b.1 : V), b.2⟩, by simp⟩
      left_inv := by
        rintro ⟨a, ha⟩
        simp
      right_inv := by
        rintro ⟨b, hb⟩
        simp }
  refine ⟨E.extendSubtype, fun v h => ?_⟩
  have hp : φ (F.equivFin.symm (F.equivFin v) : V) ∈ F := by simpa using h
  rw [Equiv.extendSubtype_apply_of_mem E _ hp]
  simp [E]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_466728.main := by
  intro V _ G F n φ
  let A : SimpleGraph (Fin F.card) := G.comap (fun a => (F.equivFin.symm a : V))
  choose σ hσ using fun i => OMA.exists_perm F (φ i).toEquiv
  have hσ' : ∀ i (a : Fin F.card) (h : φ i (F.equivFin.symm a : V) ∈ F),
      σ i a = F.equivFin ⟨φ i (F.equivFin.symm a : V), h⟩ := by
    intro i a h
    have h1 := hσ i (F.equivFin.symm a) h
    simpa using h1
  have hadj : ∀ i (a b : Fin F.card), φ i (F.equivFin.symm a : V) ∈ F →
      φ i (F.equivFin.symm b : V) ∈ F → (A.Adj (σ i a) (σ i b) ↔ A.Adj a b) := by
    intro i a b ha hb
    rw [hσ' i a ha, hσ' i b hb]
    simp only [A, SimpleGraph.comap_adj, Equiv.symm_apply_apply]
    exact (φ i).map_adj_iff
  refine ⟨Fin F.card × (Fin F.card → Bool), inferInstance, OMA.B F.card,
    ⟨fun v => (F.equivFin v, OMA.chi A (F.equivFin v)),
      fun v w h => F.equivFin.injective (congrArg Prod.fst h)⟩,
    fun i => OMA.theta (σ i)
      (OMA.flip A (σ i) (fun a => φ i (F.equivFin.symm a : V) ∈ F))
      (OMA.flip_symm A (σ i) _ (hadj i)), ?_, ?_⟩
  · intro v₁ v₂
    show G.Adj v₁ v₂ ↔ (F.equivFin v₁ ≠ F.equivFin v₂ ∧
      OMA.chi A (F.equivFin v₁) (F.equivFin v₂) ≠ OMA.chi A (F.equivFin v₂) (F.equivFin v₁))
    by_cases h : v₁ = v₂
    · subst h
      simp
    · have hne : F.equivFin v₁ ≠ F.equivFin v₂ := F.equivFin.injective.ne h
      rw [OMA.chi_ne A _ _ hne]
      simp [A, hne]
  · intro i v h
    have hd : φ i (F.equivFin.symm (F.equivFin v) : V) ∈ F := by simpa using h
    have hs : σ i (F.equivFin v) = F.equivFin ⟨φ i v, h⟩ := hσ i v h
    refine Prod.ext hs (funext fun y => ?_)
    show xor (OMA.chi A (F.equivFin v) ((σ i).symm y))
      (OMA.flip A (σ i) (fun a => φ i (F.equivFin.symm a : V) ∈ F) (F.equivFin v)
        ((σ i).symm y)) = OMA.chi A (F.equivFin ⟨φ i v, h⟩) y
    rw [← hs]
    simp only [OMA.flip, hd, if_true, Equiv.apply_symm_apply]
    cases OMA.chi A (F.equivFin v) ((σ i).symm y) <;>
      cases OMA.chi A (σ i (F.equivFin v)) y <;> rfl
