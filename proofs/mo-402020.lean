import OMAStatements.S_mo_402020
import Mathlib

/-!
The relation `Later` is an equivalence relation (compose with further steps up to a common stage),
so equality of classes is `Later`; this gives the first part. For the second part, a compatible family
is lifted by choosing representatives stage by stage (dependent recursion), each one pushed far enough
so that it commutes with the previous one; this gives a reindexed map with the given values.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_402020.main := by
  intro R _ X Y
  have hc : ∀ (Z : OMA.S_mo_402020.Ch R) {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k),
      OMA.S_mo_402020.step Z h ≫ OMA.S_mo_402020.step Z h' =
        OMA.S_mo_402020.step Z (h.trans h') :=
    fun Z _ _ _ h h' => (Z.map_comp (homOfLE h) (homOfLE h')).symm
  have hid : ∀ (Z : OMA.S_mo_402020.Ch R) (i : ℕ), OMA.S_mo_402020.step Z (le_refl i) = 𝟙 _ :=
    fun Z i => Z.map_id i
  have hEq : ∀ A : ModuleCat R, Equivalence (@OMA.S_mo_402020.Later R _ A Y) := by
    intro A
    refine ⟨fun p => ⟨p.1, le_rfl, le_rfl, rfl⟩, fun ⟨k, h, g, e⟩ => ⟨k, g, h, e.symm⟩, ?_⟩
    rintro p q r ⟨k1, h1, g1, e1⟩ ⟨k2, h2, g2, e2⟩
    refine ⟨max k1 k2, h1.trans (le_max_left _ _), g2.trans (le_max_right _ _), ?_⟩
    have e1' := congrArg (· ≫ OMA.S_mo_402020.step Y (le_max_left k1 k2)) e1
    have e2' := congrArg (· ≫ OMA.S_mo_402020.step Y (le_max_right k1 k2)) e2
    simp only [Category.assoc, hc] at e1' e2'
    exact e1'.trans e2'
  have hQ : ∀ (A : ModuleCat R) (p q : OMA.S_mo_402020.Stage A Y),
      (Quot.mk _ p : OMA.S_mo_402020.Val Y A) = Quot.mk _ q ↔ OMA.S_mo_402020.Later p q :=
    fun A _ _ => ⟨fun h => (hEq A).eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩
  refine ⟨fun a b => ⟨fun h => funext fun i => Quot.sound (h i),
    fun h i => (hQ (X.obj i) ⟨a.s i, a.f i⟩ ⟨b.s i, b.f i⟩).1 (congrFun h i)⟩, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨a, rfl⟩ i j h
    show Quot.mk _ (⟨a.s j, OMA.S_mo_402020.step X h ≫ a.f j⟩ : OMA.S_mo_402020.Stage (X.obj i) Y) =
      Quot.mk _ (⟨a.s i, a.f i⟩ : OMA.S_mo_402020.Stage (X.obj i) Y)
    refine Quot.sound ⟨a.s j, le_rfl, a.s.monotone h, ?_⟩
    rw [hid, Category.comp_id]
    exact a.comm h
  · intro hc'
    have hstep : ∀ i (q : {q : OMA.S_mo_402020.Stage (X.obj i) Y // Quot.mk _ q = t i}),
        ∃ q' : {q : OMA.S_mo_402020.Stage (X.obj (i + 1)) Y // Quot.mk _ q = t (i + 1)},
          ∃ h : q.1.1 ≤ q'.1.1, OMA.S_mo_402020.step X (Nat.le_succ i) ≫ q'.1.2 =
            q.1.2 ≫ OMA.S_mo_402020.step Y h := by
      intro i q
      obtain ⟨⟨n, φ⟩, hφ⟩ := Quot.exists_rep (t (i + 1))
      have e := hc' (Nat.le_succ i)
      rw [← hφ, ← q.2] at e
      obtain ⟨k, h1, h2, e2⟩ :=
        (hQ (X.obj i) ⟨n, OMA.S_mo_402020.step X (Nat.le_succ i) ≫ φ⟩ q.1).1 e
      refine ⟨⟨⟨k, φ ≫ OMA.S_mo_402020.step Y h1⟩, ?_⟩, h2, ?_⟩
      · exact (Quot.sound ⟨k, le_rfl, h1, by rw [hid, Category.comp_id]⟩).trans hφ
      · exact (Category.assoc _ _ _).symm.trans e2
    obtain ⟨q0, hq0⟩ := Quot.exists_rep (t 0)
    choose nxt hle hcomm using hstep
    let seq : ∀ i, {q : OMA.S_mo_402020.Stage (X.obj i) Y // Quot.mk _ q = t i} :=
      fun i => Nat.rec ⟨q0, hq0⟩ (fun i q => nxt i q) i
    have hmono : Monotone fun i => (seq i).1.1 := monotone_nat_of_le_succ fun i => hle i (seq i)
    have hgen : ∀ i j (h : i ≤ j) (hs : (seq i).1.1 ≤ (seq j).1.1),
        OMA.S_mo_402020.step X h ≫ (seq j).1.2 = (seq i).1.2 ≫ OMA.S_mo_402020.step Y hs := by
      intro i j h
      induction j, h using Nat.le_induction with
      | base =>
        intro hs
        simp only [hid, Category.id_comp, Category.comp_id]
      | succ j hij ih =>
        intro hs
        show OMA.S_mo_402020.step X _ ≫ (nxt j (seq j)).1.2 = _
        rw [← hc X hij (Nat.le_succ j), Category.assoc, hcomm j (seq j), ← Category.assoc,
          ih (hmono hij), Category.assoc, hc]
    refine ⟨⟨⟨fun i => (seq i).1.1, hmono⟩, fun i => (seq i).1.2,
      fun {i j} h => hgen i j h (hmono h)⟩, ?_⟩
    funext i
    exact (seq i).2
