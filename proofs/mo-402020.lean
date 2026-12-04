import OMAStatements.S_mo_402020
open CategoryTheory
universe u
open OMA.S_mo_402020
namespace OMAAux_S_mo_402020
variable {R : Type u} [Ring R]

lemma step_comp (Y : Ch R) {i j k : ℕ} (h1 : i ≤ j) (h2 : j ≤ k) :
    step Y h1 ≫ step Y h2 = step Y (h1.trans h2) := by
  show Y.map (homOfLE h1) ≫ Y.map (homOfLE h2) = Y.map (homOfLE (h1.trans h2))
  rw [← Y.map_comp, homOfLE_comp]

lemma step_id (Y : Ch R) (i : ℕ) : step Y (le_refl i) = 𝟙 (Y.obj i) := Y.map_id i

lemma later_equiv (A : ModuleCat.{u} R) (Y : Ch R) : Equivalence (@Later R _ A Y) where
  refl p := ⟨p.1, le_rfl, le_rfl, rfl⟩
  symm := fun ⟨k, h, g, e⟩ => ⟨k, g, h, e.symm⟩
  trans := by
    rintro p q r ⟨k, h1, g1, e1⟩ ⟨l, h2, g2, e2⟩
    refine ⟨max k l, h1.trans (le_max_left _ _), g2.trans (le_max_right _ _), ?_⟩
    calc p.2 ≫ step Y (h1.trans (le_max_left k l))
          = (p.2 ≫ step Y h1) ≫ step Y (le_max_left k l) := by rw [Category.assoc, step_comp]
      _ = (q.2 ≫ step Y g1) ≫ step Y (le_max_left k l) := by rw [e1]
      _ = (q.2 ≫ step Y h2) ≫ step Y (le_max_right k l) := by
            rw [Category.assoc, Category.assoc, step_comp, step_comp]
      _ = (r.2 ≫ step Y g2) ≫ step Y (le_max_right k l) := by rw [e2]
      _ = r.2 ≫ step Y (g2.trans (le_max_right k l)) := by rw [Category.assoc, step_comp]

lemma mk_eq (A : ModuleCat.{u} R) (Y : Ch R) (p q : Stage A Y) :
    (Quot.mk (@Later R _ A Y) p = Quot.mk (@Later R _ A Y) q) ↔ Later p q := by
  rw [Quot.eq, (later_equiv A Y).eqvGen_iff]
theorem main_aux : ∀ (R : Type u) [Ring R] (X Y : Ch R), (∀ a b : Rep X Y, Agree a b ↔ value a = value b) ∧ (∀ t : (i : ℕ) → Val Y (X.obj i), (∃ a : Rep X Y, value a = t) ↔ ∀ {i j} (h : i ≤ j), restrictVal (step X h) (t j) = t i)  := by
  intro R _ X Y
  refine ⟨fun a b => ?_, fun t => ⟨?_, fun compat => ?_⟩⟩
  · constructor
    · intro h
      funext i
      exact (mk_eq _ _ _ _).mpr (h i)
    · intro h i
      exact (mk_eq _ _ _ _).mp (congrFun h i)
  · rintro ⟨a, rfl⟩ i j h
    show Quot.mk (@Later R _ (X.obj i) Y) ⟨a.s j, step X h ≫ a.f j⟩ = Quot.mk _ ⟨a.s i, a.f i⟩
    refine (mk_eq _ _ _ _).mpr ⟨a.s j, le_rfl, a.s.monotone h, ?_⟩
    show (step X h ≫ a.f j) ≫ step Y (le_refl (a.s j)) = a.f i ≫ step Y (a.s.monotone h)
    rw [step_id, Category.comp_id]
    exact a.comm h
  · have hp : ∀ i, ∃ p : Stage (X.obj i) Y, Quot.mk (@Later R _ (X.obj i) Y) p = t i :=
      fun i => Quot.exists_rep (t i)
    choose p hp using hp
    have hc : ∀ i, Later (A := X.obj i) (Y := Y)
        ⟨(p (i+1)).1, step X (Nat.le_succ i) ≫ (p (i+1)).2⟩ (p i) := by
      intro i
      have h := compat (Nat.le_succ i)
      rw [← hp i, ← hp (i+1)] at h
      exact (mk_eq _ _ _ _).mp h
    have key : ∀ i (g : Stage (X.obj i) Y), Later g (p i) →
        ∃ g' : Stage (X.obj (i+1)) Y, Later g' (p (i+1)) ∧
          ∃ h : g.1 ≤ g'.1, step X (Nat.le_succ i) ≫ g'.2 = g.2 ≫ step Y h := by
      intro i g hg
      have h := (later_equiv (X.obj i) Y).trans (hc i) ((later_equiv (X.obj i) Y).symm hg)
      obtain ⟨k, h1, g1, e⟩ := h
      refine ⟨⟨k, (p (i+1)).2 ≫ step Y h1⟩, ⟨k, le_rfl, h1, ?_⟩, g1, ?_⟩
      · show ((p (i+1)).2 ≫ step Y h1) ≫ step Y (le_refl k) = (p (i+1)).2 ≫ step Y h1
        rw [step_id, Category.comp_id]
      · show step X (Nat.le_succ i) ≫ (p (i+1)).2 ≫ step Y h1 = g.2 ≫ step Y g1
        rw [← Category.assoc]
        exact e
    choose nxt n1 n2 n3 using key
    let G : ∀ i, {g : Stage (X.obj i) Y // Later g (p i)} := fun i =>
      Nat.rec (motive := fun i => {g : Stage (X.obj i) Y // Later g (p i)})
        ⟨p 0, (later_equiv (X.obj 0) Y).refl _⟩
        (fun i g => ⟨nxt i g.1 g.2, n1 i g.1 g.2⟩) i
    let s : ℕ →o ℕ := ⟨fun i => (G i).1.1, monotone_nat_of_le_succ (fun i => n2 i (G i).1 (G i).2)⟩
    have comm : ∀ i j (h : i ≤ j), step X h ≫ (G j).1.2 = (G i).1.2 ≫ step Y (s.monotone h) := by
      intro i j h
      induction j, h using Nat.le_induction with
      | base =>
        show step X (le_refl i) ≫ (G i).1.2 = (G i).1.2 ≫ step Y (le_refl (G i).1.1)
        rw [step_id, step_id, Category.id_comp, Category.comp_id]
      | succ j h ih =>
        have h3 : step X (Nat.le_succ j) ≫ (G (j+1)).1.2
            = (G j).1.2 ≫ step Y (n2 j (G j).1 (G j).2) := n3 j (G j).1 (G j).2
        rw [← step_comp X h (Nat.le_succ j), Category.assoc, h3, ← Category.assoc, ih, Category.assoc,
          step_comp]
    refine ⟨⟨s, fun i => (G i).1.2, fun h => comm _ _ h⟩, ?_⟩
    funext i
    rw [← hp i]
    exact (mk_eq _ _ _ _).mpr (G i).2
end OMAAux_S_mo_402020

theorem OMA.solution : type_of% @OMA.S_mo_402020.main := by exact @OMAAux_S_mo_402020.main_aux
