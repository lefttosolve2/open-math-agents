import OMAStatements.S_mo_402020

namespace OMA.P_mo_402020

open OMA.S_mo_402020 CategoryTheory

universe u

private lemma step_id {R : Type u} [Ring R] (Y : Ch R) (i : ℕ) :
    step Y (le_refl i) = 𝟙 (Y.obj i) :=
  Y.map_id i

private lemma step_comp {R : Type u} [Ring R] (Y : Ch R) {i j k : ℕ} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    step Y h₁ ≫ step Y h₂ = step Y (le_trans h₁ h₂) := by
  simpa [step] using (Y.map_comp (homOfLE h₁) (homOfLE h₂)).symm

private lemma later_refl {R : Type u} [Ring R] {A : ModuleCat.{u} R} {Y : Ch R}
    (p : Stage A Y) : Later (Y := Y) p p :=
  ⟨p.1, le_rfl, le_rfl, rfl⟩

private lemma later_symm {R : Type u} [Ring R] {A : ModuleCat.{u} R} {Y : Ch R}
    {p q : Stage A Y} (h : Later (Y := Y) p q) : Later (Y := Y) q p := by
  rcases h with ⟨k, hp, hq, heq⟩
  exact ⟨k, hq, hp, heq.symm⟩

private lemma later_trans {R : Type u} [Ring R] {A : ModuleCat.{u} R} {Y : Ch R}
    {p q r : Stage A Y} (h₁ : Later (Y := Y) p q) (h₂ : Later (Y := Y) q r) :
    Later (Y := Y) p r := by
  rcases h₁ with ⟨k₁, hp₁, hq₁, he₁⟩
  rcases h₂ with ⟨k₂, hq₂, hr₂, he₂⟩
  let m := max k₁ k₂
  have hm₁ : k₁ ≤ m := le_max_left _ _
  have hm₂ : k₂ ≤ m := le_max_right _ _
  refine ⟨m, le_trans hp₁ hm₁, le_trans hr₂ hm₂, ?_⟩
  calc
    p.2 ≫ step Y (le_trans hp₁ hm₁)
        = p.2 ≫ step Y hp₁ ≫ step Y hm₁ := by rw [step_comp]
    _ = (p.2 ≫ step Y hp₁) ≫ step Y hm₁ := by rw [Category.assoc]
    _ = (q.2 ≫ step Y hq₁) ≫ step Y hm₁ := by rw [he₁]
    _ = q.2 ≫ step Y (le_trans hq₁ hm₁) := by rw [Category.assoc, step_comp]
    _ = q.2 ≫ step Y (le_trans hq₂ hm₂) := rfl
    _ = (q.2 ≫ step Y hq₂) ≫ step Y hm₂ := by rw [← step_comp, Category.assoc]
    _ = (r.2 ≫ step Y hr₂) ≫ step Y hm₂ := by rw [he₂]
    _ = r.2 ≫ step Y (le_trans hr₂ hm₂) := by rw [Category.assoc, step_comp]

private lemma quot_eq_iff_later {R : Type u} [Ring R] {A : ModuleCat.{u} R} {Y : Ch R}
    (p q : Stage A Y) :
    (Quot.mk (@Later R _ A Y) p = Quot.mk (@Later R _ A Y) q) ↔ Later (Y := Y) p q := by
  constructor
  · intro h
    have heqv := Quot.eq.mp h
    clear h
    induction heqv with
    | rel _ _ hr => exact hr
    | refl _ => exact later_refl _
    | symm _ _ _ ih => exact later_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact later_trans ih₁ ih₂
  · exact Quot.sound

theorem solution : type_of% @OMA.S_mo_402020.main := by
  intro R _ X Y
  constructor
  · intro a b
    constructor
    · intro h
      funext i
      exact Quot.sound (h i)
    · intro h i
      exact (quot_eq_iff_later _ _).mp (congrFun h i)
  · intro t
    constructor
    · rintro ⟨a, rfl⟩ i j h
      change Quot.mk (@Later R _ (X.obj i) Y) ⟨a.s j, step X h ≫ a.f j⟩ =
        Quot.mk (@Later R _ (X.obj i) Y) ⟨a.s i, a.f i⟩
      apply Quot.sound
      refine ⟨a.s j, le_rfl, a.s.monotone h, ?_⟩
      rw [step_id, Category.comp_id]
      exact a.comm h
    · intro hcompat
      have hrep : ∀ i, ∃ p : Stage (X.obj i) Y, Quot.mk (@Later R _ (X.obj i) Y) p = t i :=
        fun i => Quot.exists_rep (t i)
      let base : (i : ℕ) → Stage (X.obj i) Y := fun i => (hrep i).choose
      have hbase : ∀ i, Quot.mk (@Later R _ (X.obj i) Y) (base i) = t i :=
        fun i => (hrep i).choose_spec
      have hstep_ex : ∀ (i : ℕ) (p : Stage (X.obj i) Y),
          Quot.mk (@Later R _ (X.obj i) Y) p = t i →
          ∃ q : Stage (X.obj (i + 1)) Y,
            Quot.mk (@Later R _ (X.obj (i + 1)) Y) q = t (i + 1) ∧
            ∃ hle : p.1 ≤ q.1, step X (Nat.le_succ i) ≫ q.2 = p.2 ≫ step Y hle := by
        intro i p hp
        have hcomp_eq : restrictVal (step X (Nat.le_succ i)) (t (i + 1)) = t i :=
          hcompat (Nat.le_succ i)
        rw [← hbase (i + 1), ← hp] at hcomp_eq
        have hlat : Later (Y := Y) ⟨(base (i + 1)).1, step X (Nat.le_succ i) ≫ (base (i + 1)).2⟩ p :=
          (quot_eq_iff_later _ _).mp hcomp_eq
        rcases hlat with ⟨k, hk1, hk2, heq⟩
        refine ⟨⟨k, (base (i + 1)).2 ≫ step Y hk1⟩, ?_, hk2, ?_⟩
        · rw [← hbase (i + 1)]
          apply Quot.sound
          refine ⟨k, le_rfl, hk1, ?_⟩
          rw [step_id, Category.comp_id]
        · rw [← Category.assoc]
          exact heq
      let seq : (i : ℕ) → {p : Stage (X.obj i) Y // Quot.mk (@Later R _ (X.obj i) Y) p = t i} :=
        Nat.rec ⟨base 0, hbase 0⟩ fun i prev =>
          ⟨(hstep_ex i prev.1 prev.2).choose, (hstep_ex i prev.1 prev.2).choose_spec.1⟩
      have hsucc : ∀ i : ℕ, ∃ hle : (seq i).1.1 ≤ (seq (i + 1)).1.1,
          step X (Nat.le_succ i) ≫ (seq (i + 1)).1.2 = (seq i).1.2 ≫ step Y hle :=
        fun i => (hstep_ex i (seq i).1 (seq i).2).choose_spec.2
      have hs_mono : Monotone (fun i => (seq i).1.1) :=
        monotone_nat_of_le_succ fun i => (hsucc i).choose
      let a : Rep X Y :=
        { s := ⟨fun i => (seq i).1.1, hs_mono⟩
          f := fun i => (seq i).1.2
          comm := by
            intro i j h
            induction h with
            | refl =>
              rw [step_id, step_id, Category.id_comp, Category.comp_id]
            | @step m hm ih =>
              obtain ⟨hle, heq⟩ := hsucc m
              calc
                step X (Nat.le_succ_of_le hm) ≫ (seq (m + 1)).1.2
                    = (step X hm ≫ step X (Nat.le_succ m)) ≫ (seq (m + 1)).1.2 := by
                      rw [step_comp]
                _ = step X hm ≫ (step X (Nat.le_succ m) ≫ (seq (m + 1)).1.2) := by
                      rw [Category.assoc]
                _ = step X hm ≫ ((seq m).1.2 ≫ step Y hle) := by rw [heq]
                _ = (step X hm ≫ (seq m).1.2) ≫ step Y hle := by rw [Category.assoc]
                _ = ((seq i).1.2 ≫ step Y (hs_mono hm)) ≫ step Y hle := by rw [ih]
                _ = (seq i).1.2 ≫ (step Y (hs_mono hm) ≫ step Y hle) := by rw [Category.assoc]
                _ = (seq i).1.2 ≫ step Y (hs_mono (Nat.le_succ_of_le hm)) := by rw [step_comp] }
      refine ⟨a, ?_⟩
      funext i
      exact (seq i).2

end OMA.P_mo_402020

theorem OMA.solution : type_of% @OMA.S_mo_402020.main :=
  OMA.P_mo_402020.solution
