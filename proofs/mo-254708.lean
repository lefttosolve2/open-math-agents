import OMAStatements.S_mo_254708

open CategoryTheory AlgebraicGeometry
open OMA.S_mo_254708

universe u

namespace OMA.P_mo_254708

/-- Every point of an `ℕ`-indexed inverse system of surjections lifts to a compatible sequence. -/
lemma lift_seq : ∀ (k : ℕ) {A : ℕ → Type u} (ρ : ∀ n, A (n + 1) → A n),
    (∀ n, Function.Surjective (ρ n)) → ∀ x : A k,
      ∃ a : ∀ n, A n, (∀ n, ρ n (a (n + 1)) = a n) ∧ a k = x
  | 0, A, ρ, hρ, x => by
    let a : ∀ n, A n := fun n => Nat.rec (motive := fun n => A n) x
      (fun n y => Function.surjInv (hρ n) y) n
    exact ⟨a, fun n => Function.surjInv_eq (hρ n) (a n), rfl⟩
  | k + 1, A, ρ, hρ, x => by
    obtain ⟨b, hb, hbk⟩ := lift_seq k (A := fun n => A (n + 1)) (fun n => ρ (n + 1))
      (fun n => hρ (n + 1)) x
    let a : ∀ n, A n := fun n => match n with
      | 0 => ρ 0 (b 0)
      | n + 1 => b n
    refine ⟨a, ?_, hbk⟩
    intro n
    cases n with
    | zero => rfl
    | succ n => exact hb n

section Ring

variable {A : ℕ → Type u} [∀ n, CommRing (A n)] (ρ : ∀ n, A (n + 1) →+* A n)

/-- The inverse limit ring of the system. -/
def lim : Subring (∀ n, A n) where
  carrier := {a | ∀ n, ρ n (a (n + 1)) = a n}
  mul_mem' := by
    intro a b ha hb
    show ∀ n, _
    intro n
    have h1 : ρ n (a (n + 1)) = a n := ha n
    have h2 : ρ n (b (n + 1)) = b n := hb n
    simp only [Pi.mul_apply, map_mul, h1, h2]
  one_mem' := by
    show ∀ n, _
    intro n
    simp
  add_mem' := by
    intro a b ha hb
    show ∀ n, _
    intro n
    have h1 : ρ n (a (n + 1)) = a n := ha n
    have h2 : ρ n (b (n + 1)) = b n := hb n
    simp only [Pi.add_apply, map_add, h1, h2]
  zero_mem' := by
    show ∀ n, _
    intro n
    simp
  neg_mem' := by
    intro a ha
    show ∀ n, _
    intro n
    have h1 : ρ n (a (n + 1)) = a n := ha n
    simp only [Pi.neg_apply, map_neg, h1]

/-- The projection `lim A → A k`. -/
def proj (k : ℕ) : lim ρ →+* A k := (Pi.evalRingHom A k).comp (lim ρ).subtype

lemma proj_surj (hρ : ∀ n, Function.Surjective (ρ n)) (k : ℕ) :
    Function.Surjective (proj ρ k) := by
  intro x
  obtain ⟨a, ha, hak⟩ := lift_seq k (fun n y => ρ n y) hρ x
  exact ⟨⟨a, ha⟩, hak⟩

lemma proj_compat (n : ℕ) : (ρ n).comp (proj ρ (n + 1)) = proj ρ n := by
  ext a
  exact a.2 n

end Ring

lemma backward (X : ℕ → Scheme.{u}) (f : ∀ n, X n ⟶ X (n + 1))
    (hf : ∀ n, IsClosedImmersion (f n)) (hX : ∀ n, IsAffine (X n)) :
    ∃ (S : Scheme.{u}) (i : ∀ n, X n ⟶ S), IsAffine S ∧ (∀ n, IsClosedImmersion (i n)) ∧
        ∀ n, f n ≫ i (n + 1) = i n := by
  let ρ : ∀ n, Γ(X (n + 1), ⊤) →+* Γ(X n, ⊤) := fun n => (f n).appTop.hom
  have hρ : ∀ n, Function.Surjective (ρ n) := fun n =>
    (IsClosedImmersion.isAffine_surjective_of_isAffine (f n)).2
  let L : CommRingCat.{u} := CommRingCat.of (lim (A := fun n => Γ(X n, ⊤)) ρ)
  let πc : ∀ n, L ⟶ Γ(X n, ⊤) := fun n =>
    CommRingCat.ofHom (proj (A := fun n => Γ(X n, ⊤)) ρ n)
  have hπ : ∀ n, IsClosedImmersion (Spec.map (πc n)) := fun n =>
    IsClosedImmersion.spec_of_surjective _ (proj_surj (A := fun n => Γ(X n, ⊤)) ρ hρ n)
  refine ⟨Spec L, fun n => (X n).isoSpec.hom ≫ Spec.map (πc n), inferInstance, ?_, ?_⟩
  · intro n
    have := hπ n
    infer_instance
  · intro n
    have hc : πc (n + 1) ≫ (f n).appTop = πc n := by
      ext a
      exact a.2 n
    rw [← Scheme.isoSpec_hom_naturality_assoc, ← Spec.map_comp, hc]

end OMA.P_mo_254708

theorem OMA.solution : type_of% @OMA.S_mo_254708.main := by
  intro X f hf
  constructor
  · rintro ⟨S, i, hS, hi, -⟩ n
    have := hi n
    exact (IsClosedImmersion.isAffine_surjective_of_isAffine (i n)).1
  · intro hX
    exact OMA.P_mo_254708.backward X f hf hX
