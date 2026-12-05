import OMAStatements.S_mo_402020
import Mathlib

namespace OMA.S_mo_402020
open CategoryTheory
universe u
variable {R : Type u} [Ring R]

theorem step_comp' (Y : Ch R) {i j k : ℕ} (h₁ : i ≤ j) (h₂ : j ≤ k) (h₃ : i ≤ k) :
    step Y h₁ ≫ step Y h₂ = step Y h₃ := by
  show Y.map (homOfLE h₁) ≫ Y.map (homOfLE h₂) = Y.map (homOfLE h₃)
  rw [← Y.map_comp]
  rfl

theorem step_self (Y : Ch R) {i : ℕ} (h : i ≤ i) : step Y h = 𝟙 (Y.obj i) := by
  show Y.map (homOfLE h) = 𝟙 (Y.obj i)
  have e : homOfLE h = 𝟙 i := Subsingleton.elim _ _
  rw [e, Y.map_id]

theorem later_refl {A : ModuleCat.{u} R} {Y : Ch R} (p : Stage A Y) : Later p p :=
  ⟨p.1, le_rfl, le_rfl, rfl⟩

theorem later_symm {A : ModuleCat.{u} R} {Y : Ch R} {p q : Stage A Y} (h : Later p q) :
    Later q p := by
  obtain ⟨k, h, g, e⟩ := h
  exact ⟨k, g, h, e.symm⟩

theorem later_trans {A : ModuleCat.{u} R} {Y : Ch R} {p q r : Stage A Y}
    (h₁ : Later p q) (h₂ : Later q r) : Later p r := by
  obtain ⟨k, h, g, e⟩ := h₁
  obtain ⟨k', h', g', e'⟩ := h₂
  refine ⟨max k k', h.trans (le_max_left _ _), g'.trans (le_max_right _ _), ?_⟩
  calc p.2 ≫ step Y (h.trans (le_max_left k k'))
      = (p.2 ≫ step Y h) ≫ step Y (le_max_left k k') := by
        rw [Category.assoc, step_comp' Y h (le_max_left k k') (h.trans (le_max_left k k'))]
    _ = (q.2 ≫ step Y g) ≫ step Y (le_max_left k k') := by rw [e]
    _ = q.2 ≫ step Y (g.trans (le_max_left k k')) := by
        rw [Category.assoc, step_comp' Y g (le_max_left k k') (g.trans (le_max_left k k'))]
    _ = (q.2 ≫ step Y h') ≫ step Y (le_max_right k k') := by
        rw [Category.assoc, step_comp' Y h' (le_max_right k k') (g.trans (le_max_left k k'))]
    _ = (r.2 ≫ step Y g') ≫ step Y (le_max_right k k') := by rw [e']
    _ = r.2 ≫ step Y (g'.trans (le_max_right k k')) := by
        rw [Category.assoc, step_comp' Y g' (le_max_right k k') (g'.trans (le_max_right k k'))]

theorem mk_eq_iff {A : ModuleCat.{u} R} {Y : Ch R} (p q : Stage A Y) :
    Quot.mk (@Later R _ A Y) p = Quot.mk (@Later R _ A Y) q ↔ Later p q := by
  constructor
  · intro h
    have hgen := Quot.eqvGen_exact h
    clear h
    induction hgen with
    | rel x y hxy => exact hxy
    | refl x => exact later_refl x
    | symm x y _ ih => exact later_symm ih
    | trans x y z _ _ ih₁ ih₂ => exact later_trans ih₁ ih₂
  · intro h
    exact Quot.sound h

theorem part1 (X Y : Ch R) (a b : Rep X Y) : Agree a b ↔ value a = value b := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  exact (mk_eq_iff (Y := Y) ⟨a.s i, a.f i⟩ ⟨b.s i, b.f i⟩).symm

theorem part2_fwd (X Y : Ch R) (a : Rep X Y) {i j : ℕ} (h : i ≤ j) :
    restrictVal (step X h) (value a j) = value a i := by
  show Quot.mk (@Later R _ (X.obj i) Y) ⟨a.s j, step X h ≫ a.f j⟩
    = Quot.mk (@Later R _ (X.obj i) Y) ⟨a.s i, a.f i⟩
  apply Quot.sound
  refine ⟨a.s j, le_rfl, a.s.monotone h, ?_⟩
  show (step X h ≫ a.f j) ≫ step Y (le_refl (a.s j)) = a.f i ≫ step Y (a.s.monotone h)
  rw [step_self, Category.comp_id, a.comm h]

theorem step_lemma (X Y : Ch R) (t : (i : ℕ) → Val Y (X.obj i))
    (hcomp : ∀ {i j : ℕ} (h : i ≤ j), restrictVal (step X h) (t j) = t i) (n : ℕ)
    (d : {p : Stage (X.obj n) Y // Quot.mk (@Later R _ (X.obj n) Y) p = t n}) :
    ∃ d' : {p : Stage (X.obj (n + 1)) Y // Quot.mk (@Later R _ (X.obj (n + 1)) Y) p = t (n + 1)},
      ∃ hle : d.1.1 ≤ d'.1.1,
        step X (Nat.le_succ n) ≫ d'.1.2 = d.1.2 ≫ step Y hle := by
  obtain ⟨⟨σ, φ⟩, hσ⟩ := Quot.exists_rep (t (n + 1))
  have h0 := @hcomp n (n + 1) (Nat.le_succ n)
  rw [← hσ] at h0
  have h1 : Quot.mk (@Later R _ (X.obj n) Y) ⟨σ, step X (Nat.le_succ n) ≫ φ⟩
      = Quot.mk (@Later R _ (X.obj n) Y) d.1 := h0.trans d.2.symm
  obtain ⟨k, h₁, h₂, e⟩ := (mk_eq_iff _ _).1 h1
  refine ⟨⟨⟨k, φ ≫ step Y h₁⟩, ?_⟩, h₂, ?_⟩
  · rw [← hσ]
    apply Quot.sound
    refine ⟨k, le_rfl, h₁, ?_⟩
    show (φ ≫ step Y h₁) ≫ step Y (le_refl k) = φ ≫ step Y h₁
    rw [step_self, Category.comp_id]
  · show step X (Nat.le_succ n) ≫ (φ ≫ step Y h₁) = d.1.2 ≫ step Y h₂
    rw [← Category.assoc]
    exact e

theorem exists_seq (X Y : Ch R) (t : (i : ℕ) → Val Y (X.obj i))
    (hcomp : ∀ {i j : ℕ} (h : i ≤ j), restrictVal (step X h) (t j) = t i) :
    ∃ F : (n : ℕ) → {p : Stage (X.obj n) Y // Quot.mk (@Later R _ (X.obj n) Y) p = t n},
      ∀ n, ∃ hle : (F n).1.1 ≤ (F (n + 1)).1.1,
        step X (Nat.le_succ n) ≫ (F (n + 1)).1.2 = (F n).1.2 ≫ step Y hle := by
  choose next hle hnext using step_lemma X Y t @hcomp
  obtain ⟨p0, hp0⟩ := Quot.exists_rep (t 0)
  exact ⟨fun n => Nat.rec
      (motive := fun n => {p : Stage (X.obj n) Y // Quot.mk (@Later R _ (X.obj n) Y) p = t n})
      ⟨p0, hp0⟩ (fun n d => next n d) n,
    fun n => ⟨hle n _, hnext n _⟩⟩

theorem part2_bwd (X Y : Ch R) (t : (i : ℕ) → Val Y (X.obj i))
    (hcomp : ∀ {i j : ℕ} (h : i ≤ j), restrictVal (step X h) (t j) = t i) :
    ∃ a : Rep X Y, value a = t := by
  obtain ⟨F, hF⟩ := exists_seq X Y t @hcomp
  have mono : Monotone (fun i => (F i).1.1) := monotone_nat_of_le_succ (fun n => (hF n).1)
  have key : ∀ n, step X (Nat.le_succ n) ≫ (F (n + 1)).1.2
      = (F n).1.2 ≫ step Y (mono (Nat.le_succ n)) := fun n => (hF n).2
  have comm : ∀ {i j : ℕ} (h : i ≤ j),
      step X h ≫ (F j).1.2 = (F i).1.2 ≫ step Y (mono h) := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base =>
      rw [step_self X, step_self Y, Category.id_comp, Category.comp_id]
    | succ j hij ih =>
      calc step X (hij.trans (Nat.le_succ j)) ≫ (F (j + 1)).1.2
          = (step X hij ≫ step X (Nat.le_succ j)) ≫ (F (j + 1)).1.2 := by
            rw [step_comp' X hij (Nat.le_succ j) (hij.trans (Nat.le_succ j))]
        _ = step X hij ≫ ((F j).1.2 ≫ step Y (mono (Nat.le_succ j))) := by
            rw [Category.assoc, key j]
        _ = ((F i).1.2 ≫ step Y (mono hij)) ≫ step Y (mono (Nat.le_succ j)) := by
            rw [← Category.assoc, ih]
        _ = (F i).1.2 ≫ step Y (mono (hij.trans (Nat.le_succ j))) := by
            rw [Category.assoc, step_comp' Y (mono hij) (mono (Nat.le_succ j))
              (mono (hij.trans (Nat.le_succ j)))]
  refine ⟨⟨⟨fun i => (F i).1.1, mono⟩, fun i => (F i).1.2, fun {i j} h => comm h⟩, ?_⟩
  funext i
  exact (F i).2

end OMA.S_mo_402020

theorem OMA.solution : type_of% @OMA.S_mo_402020.main := by
  intro R _ X Y
  refine ⟨fun a b => OMA.S_mo_402020.part1 X Y a b,
    fun t => ⟨?_, fun h => OMA.S_mo_402020.part2_bwd X Y t @h⟩⟩
  rintro ⟨a, rfl⟩ i j h
  exact OMA.S_mo_402020.part2_fwd X Y a h
