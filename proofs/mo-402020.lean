import OMAStatements.S_mo_402020

-- Problem: Chains of modules and direct limits
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA.S_mo_402020
open CategoryTheory
universe u

section
variable {R : Type u} [Ring R]

lemma step_comp' (Y : Ch R) {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    step Y h ≫ step Y h' = step Y (h.trans h') := by
  show Y.map _ ≫ Y.map _ = Y.map _
  rw [← Functor.map_comp]
  exact congrArg Y.map (Subsingleton.elim _ _)

lemma step_refl' (Y : Ch R) {i : ℕ} (h : i ≤ i) : step Y h = 𝟙 _ := by
  show Y.map _ = _
  rw [show homOfLE h = 𝟙 i from Subsingleton.elim _ _, Y.map_id]

lemma later_refl' {A : ModuleCat.{u} R} {Y : Ch R} (p : Stage A Y) : Later p p :=
  ⟨p.1, le_rfl, le_rfl, rfl⟩

lemma later_symm' {A : ModuleCat.{u} R} {Y : Ch R} {p q : Stage A Y} :
    Later p q → Later q p := fun ⟨k, h, g, e⟩ => ⟨k, g, h, e.symm⟩

lemma later_lift' {A : ModuleCat.{u} R} {Y : Ch R} {p q : Stage A Y} (k m : ℕ)
    (h : p.1 ≤ k) (g : q.1 ≤ k) (e : p.2 ≫ step Y h = q.2 ≫ step Y g) (hkm : k ≤ m) :
    p.2 ≫ step Y (h.trans hkm) = q.2 ≫ step Y (g.trans hkm) := by
  rw [← step_comp' Y h hkm, ← step_comp' Y g hkm, ← Category.assoc, ← Category.assoc, e]

lemma later_trans' {A : ModuleCat.{u} R} {Y : Ch R} {p q r : Stage A Y} :
    Later p q → Later q r → Later p r := by
  rintro ⟨k, h, g, e⟩ ⟨k', h', g', e'⟩
  refine ⟨max k k', h.trans (le_max_left _ _), g'.trans (le_max_right _ _), ?_⟩
  rw [later_lift' k _ h g e (le_max_left k k')]
  exact later_lift' k' _ h' g' e' (le_max_right k k')

lemma later_equiv' {A : ModuleCat.{u} R} {Y : Ch R} : Equivalence (@Later R _ A Y) :=
  ⟨fun p => later_refl' p, fun h => later_symm' h, fun h1 h2 => later_trans' h1 h2⟩

end

def sseq (n0 : ℕ) (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => n0
  | i + 1 => max (sseq n0 K i) (K i)

end OMA.S_mo_402020

open CategoryTheory OMA.S_mo_402020 in
theorem OMA.solution : type_of% @OMA.S_mo_402020.main := by
  intro R _ X Y
  refine ⟨fun a b => ⟨fun hab => funext fun i => Quot.sound (hab i), fun hv i => ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · exact later_equiv'.eqvGen_iff.mp (Quot.eqvGen_exact (congrFun hv i))
  · rintro ⟨a, rfl⟩ i j h
    show Quot.mk (@Later R _ (X.obj i) Y) (⟨a.s j, step X h ≫ a.f j⟩ : Stage (X.obj i) Y) =
      Quot.mk _ (⟨a.s i, a.f i⟩ : Stage (X.obj i) Y)
    apply Quot.sound
    refine ⟨a.s j, le_rfl, a.s.monotone h, ?_⟩
    show (step X h ≫ a.f j) ≫ step Y (le_refl (a.s j)) = a.f i ≫ step Y (a.s.monotone h)
    rw [step_refl', Category.comp_id]
    exact a.comm h
  · intro ht
    choose rep hrep using fun i => Quot.exists_rep (t i)
    have hc : ∀ i, Later (Y := Y) ⟨(rep (i+1)).1, step X (Nat.le_succ i) ≫ (rep (i+1)).2⟩ (rep i) := by
      intro i
      have h1 := ht (Nat.le_succ i)
      rw [← hrep, ← hrep] at h1
      have h2 : Quot.mk (@Later R _ (X.obj i) Y)
          ⟨(rep (i+1)).1, step X (Nat.le_succ i) ≫ (rep (i+1)).2⟩ = Quot.mk _ (rep i) := h1
      exact later_equiv'.eqvGen_iff.mp (Quot.eqvGen_exact h2)
    choose K hK1 hK2 hK3 using hc
    let s0 : ℕ → ℕ := sseq (rep 0).1 K
    have hge : ∀ i, (rep i).1 ≤ s0 i := by
      intro i
      cases i with
      | zero => exact le_rfl
      | succ i => exact (hK1 i).trans (le_max_right _ _)
    have hmono : ∀ i, s0 i ≤ s0 (i+1) := fun i => le_max_left _ _
    have hKs : ∀ i, K i ≤ s0 (i+1) := fun i => le_max_right _ _
    let f : (i : ℕ) → X.obj i ⟶ Y.obj (s0 i) := fun i => (rep i).2 ≫ step Y (hge i)
    have hsucc : ∀ i, step X (Nat.le_succ i) ≫ f (i+1) = f i ≫ step Y (hmono i) := by
      intro i
      calc step X (Nat.le_succ i) ≫ (rep (i+1)).2 ≫ step Y (hge (i+1))
          = (step X (Nat.le_succ i) ≫ (rep (i+1)).2) ≫ step Y (hK1 i) ≫ step Y (hKs i) := by
            rw [step_comp', Category.assoc]
        _ = ((rep i).2 ≫ step Y (hK2 i)) ≫ step Y (hKs i) := by rw [← Category.assoc, hK3 i]
        _ = ((rep i).2 ≫ step Y (hge i)) ≫ step Y (hmono i) := by
            rw [Category.assoc, Category.assoc, step_comp', step_comp']
    let s : ℕ →o ℕ := ⟨s0, monotone_nat_of_le_succ hmono⟩
    have hcomm : ∀ {i j : ℕ} (h : i ≤ j), step X h ≫ f j = f i ≫ step Y (s.monotone h) := by
      intro i j h
      induction j, h using Nat.le_induction with
      | base => rw [step_refl', step_refl', Category.id_comp, Category.comp_id]
      | succ j hij ih =>
        rw [← step_comp' X hij (Nat.le_succ j), Category.assoc, hsucc j, ← Category.assoc, ih,
          Category.assoc, step_comp']
    refine ⟨⟨s, f, fun h => hcomm h⟩, funext fun i => ?_⟩
    rw [← hrep i]
    apply Quot.sound
    refine ⟨s0 i, le_rfl, hge i, ?_⟩
    show ((rep i).2 ≫ step Y (hge i)) ≫ step Y (le_refl (s0 i)) = (rep i).2 ≫ step Y (hge i)
    rw [step_refl', Category.comp_id]
