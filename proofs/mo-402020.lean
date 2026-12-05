import OMAStatements.S_mo_402020
import Mathlib

open CategoryTheory OMA.S_mo_402020

universe u

variable {R : Type u} [Ring R]

theorem S402020_step_comp (Y : Ch R) {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (hg : i ≤ k) :
    step Y h ≫ step Y g = step Y hg := by
  show Y.map _ ≫ Y.map _ = Y.map _
  rw [← Y.map_comp]
  exact congrArg Y.map (Subsingleton.elim _ _)

theorem S402020_step_refl (Y : Ch R) (i : ℕ) (h : i ≤ i) : step Y h = 𝟙 (Y.obj i) := by
  show Y.map _ = _
  rw [← Y.map_id]
  exact congrArg Y.map (Subsingleton.elim _ _)

theorem S402020_push {A : ModuleCat.{u} R} {Y : Ch R} (p q : Stage A Y) {k m : ℕ}
    (h : p.1 ≤ k) (g : q.1 ≤ k) (e : p.2 ≫ step Y h = q.2 ≫ step Y g) (hk : k ≤ m) :
    p.2 ≫ step Y (h.trans hk) = q.2 ≫ step Y (g.trans hk) := by
  rw [← S402020_step_comp Y h hk (h.trans hk), ← S402020_step_comp Y g hk (g.trans hk),
    ← Category.assoc, ← Category.assoc, e]

theorem S402020_equiv (A : ModuleCat.{u} R) (Y : Ch R) : Equivalence (@Later R _ A Y) := by
  refine ⟨fun p => ⟨p.1, le_rfl, le_rfl, rfl⟩, ?_, ?_⟩
  · rintro p q ⟨k, h, g, e⟩
    exact ⟨k, g, h, e.symm⟩
  · rintro p q r ⟨k, h, g, e⟩ ⟨k', h', g', e'⟩
    refine ⟨max k k', h.trans (le_max_left _ _), g'.trans (le_max_right _ _), ?_⟩
    exact (S402020_push p q h g e (le_max_left _ _)).trans
      (S402020_push q r h' g' e' (le_max_right _ _))

theorem S402020_next (X Y : Ch R) (t : (i : ℕ) → Val Y (X.obj i))
    (hc : ∀ (i j : ℕ) (h : i ≤ j), restrictVal (step X h) (t j) = t i) (i : ℕ)
    (p : Stage (X.obj i) Y) (hp : Quot.mk (@Later R _ (X.obj i) Y) p = t i) :
    ∃ p' : Stage (X.obj (i + 1)) Y, Quot.mk (@Later R _ (X.obj (i + 1)) Y) p' = t (i + 1) ∧
      ∃ g : p.1 ≤ p'.1, step X (Nat.le_succ i) ≫ p'.2 = p.2 ≫ step Y g := by
  obtain ⟨q, hq⟩ := Quot.exists_rep (t (i + 1))
  have h1 := hc i (i + 1) (Nat.le_succ i)
  rw [← hq, ← hp] at h1
  have h2 : Later (⟨q.1, step X (Nat.le_succ i) ≫ q.2⟩ : Stage (X.obj i) Y) p :=
    ((S402020_equiv (X.obj i) Y).quot_mk_eq_iff _ _).mp h1
  obtain ⟨k, h, g, e⟩ := h2
  refine ⟨⟨k, q.2 ≫ step Y h⟩, ?_, g, ?_⟩
  · rw [← hq]
    exact Quot.sound ⟨k, le_rfl, h,
      (congrArg (fun z => (q.2 ≫ step Y h) ≫ z) (S402020_step_refl Y k le_rfl)).trans
        (Category.comp_id _)⟩
  · exact (Category.assoc _ _ _).symm.trans e

noncomputable def S402020_G (X Y : Ch R) (t : (i : ℕ) → Val Y (X.obj i))
    (hc : ∀ (i j : ℕ) (h : i ≤ j), restrictVal (step X h) (t j) = t i) :
    (i : ℕ) → {p : Stage (X.obj i) Y // Quot.mk (@Later R _ (X.obj i) Y) p = t i}
  | 0 => ⟨Classical.choose (Quot.exists_rep (t 0)), Classical.choose_spec (Quot.exists_rep (t 0))⟩
  | i + 1 => ⟨Classical.choose (S402020_next X Y t hc i (S402020_G X Y t hc i).1
        (S402020_G X Y t hc i).2),
      (Classical.choose_spec (S402020_next X Y t hc i (S402020_G X Y t hc i).1
        (S402020_G X Y t hc i).2)).1⟩

theorem S402020_G_succ (X Y : Ch R) (t : (i : ℕ) → Val Y (X.obj i))
    (hc : ∀ (i j : ℕ) (h : i ≤ j), restrictVal (step X h) (t j) = t i) (i : ℕ) :
    ∃ g : (S402020_G X Y t hc i).1.1 ≤ (S402020_G X Y t hc (i + 1)).1.1,
      step X (Nat.le_succ i) ≫ (S402020_G X Y t hc (i + 1)).1.2
        = (S402020_G X Y t hc i).1.2 ≫ step Y g :=
  (Classical.choose_spec (S402020_next X Y t hc i (S402020_G X Y t hc i).1
    (S402020_G X Y t hc i).2)).2

theorem S402020_G_mono (X Y : Ch R) (t : (i : ℕ) → Val Y (X.obj i))
    (hc : ∀ (i j : ℕ) (h : i ≤ j), restrictVal (step X h) (t j) = t i) :
    Monotone (fun i => (S402020_G X Y t hc i).1.1) :=
  monotone_nat_of_le_succ fun i => (S402020_G_succ X Y t hc i).choose

theorem S402020_G_comm (X Y : Ch R) (t : (i : ℕ) → Val Y (X.obj i))
    (hc : ∀ (i j : ℕ) (h : i ≤ j), restrictVal (step X h) (t j) = t i) (i j : ℕ) (h : i ≤ j) :
    ∀ g : (S402020_G X Y t hc i).1.1 ≤ (S402020_G X Y t hc j).1.1,
      step X h ≫ (S402020_G X Y t hc j).1.2 = (S402020_G X Y t hc i).1.2 ≫ step Y g := by
  induction j, h using Nat.le_induction with
  | base =>
    intro g
    rw [S402020_step_refl X i _, S402020_step_refl Y _ g, Category.id_comp, Category.comp_id]
  | succ j h ih =>
    intro g
    obtain ⟨g', e⟩ := S402020_G_succ X Y t hc j
    have hm : (S402020_G X Y t hc i).1.1 ≤ (S402020_G X Y t hc j).1.1 :=
      S402020_G_mono X Y t hc h
    rw [← S402020_step_comp X h (Nat.le_succ j), Category.assoc, e, ← Category.assoc, ih hm,
      Category.assoc]
    exact congrArg (fun z => (S402020_G X Y t hc i).1.2 ≫ z) (S402020_step_comp Y hm g' g)

theorem OMA.solution : type_of% @OMA.S_mo_402020.main := by
  intro R _ X Y
  refine ⟨fun a b => ⟨fun h => ?_, fun h i => ?_⟩, fun t => ⟨?_, fun hc => ?_⟩⟩
  · funext i
    exact Quot.sound (h i)
  · have h1 : Quot.mk (@Later R _ (X.obj i) Y) ⟨a.s i, a.f i⟩ = Quot.mk _ ⟨b.s i, b.f i⟩ :=
      congrFun h i
    exact ((S402020_equiv (X.obj i) Y).quot_mk_eq_iff _ _).mp h1
  · rintro ⟨a, rfl⟩ i j h
    show Quot.mk (@Later R _ (X.obj i) Y) ⟨a.s j, step X h ≫ a.f j⟩ = Quot.mk _ ⟨a.s i, a.f i⟩
    refine Quot.sound ⟨a.s j, le_rfl, a.s.monotone h, ?_⟩
    show (step X h ≫ a.f j) ≫ step Y _ = a.f i ≫ step Y _
    rw [a.comm h, S402020_step_refl Y _ _, Category.comp_id]
  · have hc' : ∀ (i j : ℕ) (h : i ≤ j), restrictVal (step X h) (t j) = t i := fun i j h => hc h
    refine ⟨⟨⟨fun i => (S402020_G X Y t hc' i).1.1, S402020_G_mono X Y t hc'⟩,
      fun i => (S402020_G X Y t hc' i).1.2,
      fun {i j} h => S402020_G_comm X Y t hc' i j h _⟩, ?_⟩
    funext i
    exact (S402020_G X Y t hc' i).2
