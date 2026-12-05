import OMAStatements.S_mo_228113
import Mathlib

namespace OMA.SG

open OMA.S_mo_228113

inductive Sg (X : Type) where
  | x : X → Sg X
  | t : Sg X
  | e : Sg X
  | z : Sg X

noncomputable def Sg.mul {X : Type} (r : X → X → Prop) : Sg X → Sg X → Sg X
  | .x a, .x b => @ite _ (r a b) (Classical.propDecidable _) Sg.e Sg.z
  | .x _, .t => Sg.e
  | _, _ => Sg.z

lemma Sg.mul_assoc' {X : Type} (r : X → X → Prop) (a b c : Sg X) :
    Sg.mul r (Sg.mul r a b) c = Sg.mul r a (Sg.mul r b c) := by
  have h1 : ∀ a b : Sg X, Sg.mul r a b = Sg.e ∨ Sg.mul r a b = Sg.z := by
    intro a b
    cases a with
    | x a =>
      cases b with
      | x b => by_cases hr : r a b <;> simp [Sg.mul, hr]
      | t => simp [Sg.mul]
      | e => simp [Sg.mul]
      | z => simp [Sg.mul]
    | t => right; cases b <;> rfl
    | e => right; cases b <;> rfl
    | z => right; cases b <;> rfl
  have h2 : ∀ c : Sg X, Sg.mul r Sg.e c = Sg.z := by intro c; cases c <;> rfl
  have h3 : ∀ c : Sg X, Sg.mul r Sg.z c = Sg.z := by intro c; cases c <;> rfl
  have h4 : ∀ a : Sg X, Sg.mul r a Sg.e = Sg.z := by intro a; cases a <;> rfl
  have h5 : ∀ a : Sg X, Sg.mul r a Sg.z = Sg.z := by intro a; cases a <;> rfl
  rcases h1 a b with h | h <;> rcases h1 b c with h' | h' <;> simp [h, h', h2, h3, h4, h5]

noncomputable def Sg.semigroup {X : Type} (r : X → X → Prop) : Semigroup (Sg X) where
  mul := Sg.mul r
  mul_assoc := Sg.mul_assoc' r

lemma key {X S : Type} [Semigroup S] (r : X → X → Prop) (t e : S) (φ : X → S)
    (hinj : Function.Injective φ)
    (hmem : ∀ a b, φ a * φ b = e ↔ r a b)
    (htest : ∀ s : S, s * t = e ↔ ∃ a, s = φ a) :
    ∀ {n : ℕ} (p : F MemAt n) (v : Fin n → X),
      Holds (mi r) p v ↔ Holds (si t e) (tr p) (fun i => φ (v i)) := by
  intro n p
  induction p with
  | a q =>
    intro v
    cases q with
    | eq i j => exact ⟨fun h => congrArg φ h, fun h => hinj h⟩
    | mem i j => exact (hmem _ _).symm
  | bot => intro v; exact Iff.rfl
  | imp p q ihp ihq => intro v; exact imp_congr (ihp v) (ihq v)
  | @all n p ih =>
    intro v
    have hc : ∀ y : X, (fun i => φ ((Fin.cons y v : Fin (n + 1) → X) i)) =
        (Fin.cons (φ y) (fun i => φ (v i)) : Fin (n + 1) → S) := by
      intro y
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
    constructor
    · intro h s hs
      have hs' : s * t = e := hs
      obtain ⟨y, rfl⟩ := (htest s).1 hs'
      have h1 := (ih (Fin.cons y v)).1 (h y)
      rw [hc] at h1
      exact h1
    · intro h y
      refine (ih (Fin.cons y v)).2 ?_
      rw [hc]
      exact h (φ y) ((htest (φ y)).2 ⟨y, rfl⟩)

end OMA.SG

open OMA.SG OMA.S_mo_228113 in
theorem OMA.solution : type_of% @OMA.S_mo_228113.main := by
  intro T
  constructor
  · rintro ⟨X, hX, r, hT⟩
    letI : Semigroup (Sg X) := Sg.semigroup r
    obtain ⟨x0⟩ := hX
    refine ⟨Sg X, Sg.semigroup r, Sg.t, Sg.e, ⟨Sg.x x0, rfl⟩, fun p hp => ?_⟩
    have hmem : ∀ a b : X, (Sg.x a : Sg X) * Sg.x b = Sg.e ↔ r a b := by
      intro a b
      show Sg.mul r (Sg.x a) (Sg.x b) = Sg.e ↔ r a b
      by_cases hr : r a b <;> simp [Sg.mul, hr]
    have htest : ∀ s : Sg X, s * Sg.t = Sg.e ↔ ∃ a, s = Sg.x a := by
      intro s
      show Sg.mul r s Sg.t = Sg.e ↔ ∃ a, s = Sg.x a
      cases s <;> simp [Sg.mul]
    have hk := key r (Sg.t : Sg X) Sg.e Sg.x (fun a b h => Sg.x.inj h) hmem htest p Fin.elim0
    have h0 : (fun i => Sg.x ((Fin.elim0 : Fin 0 → X) i)) = (Fin.elim0 : Fin 0 → Sg X) :=
      Subsingleton.elim _ _
    rw [h0] at hk
    exact hk.1 (hT p hp)
  · rintro ⟨S, inst, t, e, ⟨x0, hx0⟩, hT⟩
    refine ⟨{y : S // y * t = e}, ⟨⟨x0, hx0⟩⟩, fun a b => a.1 * b.1 = e, fun p hp => ?_⟩
    have hk := key (X := {y : S // y * t = e}) (fun a b => a.1 * b.1 = e) t e Subtype.val
      Subtype.val_injective (fun a b => Iff.rfl)
      (fun s => ⟨fun h => ⟨⟨s, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩) p Fin.elim0
    have h0 : (fun i => Subtype.val ((Fin.elim0 : Fin 0 → {y : S // y * t = e}) i)) =
        (Fin.elim0 : Fin 0 → S) := Subsingleton.elim _ _
    rw [h0] at hk
    exact hk.2 (hT p hp)
