import OMAReductions.R_oeis_a152139_R1

/-!
# The cross-overlap case by proper self-overlaps

The three hypotheses distinguish two bordered words, exactly one bordered
word, and two unbordered words. The last class has a construction from
binary autocorrelations of the longest shared overlaps.

Credit: @pRizz
-/

namespace OMA.R_oeis_a152139_R1_H2_R1

open OMA.S_oeis_a152139

/-- Both words have a proper self-overlap. -/
def H1 : Prop :=
  ∀ (m q : ℕ) (_ : 0 < m) (x y : Fin m → Fin q), x ≠ y →
    (∃ i, cor x y i = true ∨ cor y x i = true) →
    (∃ i : Fin m, 0 < i.val ∧ cor x x i = true) →
    (∃ i : Fin m, 0 < i.val ∧ cor y y i = true) →
    ∃ X Y : Fin m → Fin 4, corMat X Y = corMat x y

/-- Exactly one word has a proper self-overlap. -/
def H2 : Prop :=
  ∀ (m q : ℕ) (_ : 0 < m) (x y : Fin m → Fin q), x ≠ y →
    (∃ i, cor x y i = true ∨ cor y x i = true) →
    (∃ i : Fin m, 0 < i.val ∧ cor x x i = true) →
    (∀ i : Fin m, 0 < i.val → cor y y i = false) →
    ∃ X Y : Fin m → Fin 4, corMat X Y = corMat x y

/-- Both words are unbordered. -/
def H3 : Prop :=
  ∀ (m q : ℕ) (_ : 0 < m) (x y : Fin m → Fin q), x ≠ y →
    (∃ i, cor x y i = true ∨ cor y x i = true) →
    (∀ i : Fin m, 0 < i.val → cor x x i = false) →
    (∀ i : Fin m, 0 < i.val → cor y y i = false) →
    ∃ X Y : Fin m → Fin 4, corMat X Y = corMat x y

theorem main : H1 → H2 → H3 → OMA.R_oeis_a152139_R1.H2 := by
  classical
  intro both one neither m hm R closed distinct cross
  let F (a b : Bool × Fin m) : Prop :=
    ∃ s ∈ R, ∃ j k : Fin m, k.val = s.2.2.val + j.val ∧ a = (s.1, k) ∧ b = (s.2.1, j)
  let : Fintype (Quot F) := Fintype.ofFinite _
  let q := Fintype.card (Quot F)
  let e : Quot F ≃ Fin q := Fintype.equivFin _
  let f (a : Bool) (i : Fin m) := e (Quot.mk F (a, i))
  have old (a b : Bool) (i : Fin m) : cor (f a) (f b) i = true ↔ (a, b, i) ∈ R := by
    rw [cor, decide_eq_true_eq]
    constructor
    · intro h
      apply closed (a, b, i)
      intro j k hk
      exact e.injective (h j k hk)
    · intro h j k hk
      exact congrArg e (Quot.sound ⟨(a, b, i), h, j, k, hk, rfl, rfl⟩)
  let x := f false
  let y := f true
  have hxy : x ≠ y := by
    intro h
    let zero : Fin m := ⟨0, hm⟩
    apply distinct zero rfl
    apply (old false true zero).mp
    change cor x y zero = true
    rw [h, cor, decide_eq_true_eq]
    intro j k hk
    have eq : k = j := Fin.ext (by simpa [zero] using hk)
    exact congrArg y eq
  have cross' : ∃ i, cor x y i = true ∨ cor y x i = true := by
    obtain ⟨⟨a, b, i⟩, hs, hne⟩ := cross
    cases a <;> cases b
    · exact False.elim (hne rfl)
    · exact ⟨i, Or.inl ((old false true i).mpr hs)⟩
    · exact ⟨i, Or.inr ((old true false i).mpr hs)⟩
    · exact False.elim (hne rfl)
  have existsNew : ∃ X Y : Fin m → Fin 4, corMat X Y = corMat x y := by
    have unbordered (w : Fin m → Fin q)
        (h : ¬ ∃ i : Fin m, 0 < i.val ∧ cor w w i = true) :
        ∀ i : Fin m, 0 < i.val → cor w w i = false := by
      intro i hi
      cases e : cor w w i
      · rfl
      · exact False.elim (h ⟨i, hi, e⟩)
    by_cases hx : ∃ i : Fin m, 0 < i.val ∧ cor x x i = true
    · by_cases hy : ∃ i : Fin m, 0 < i.val ∧ cor y y i = true
      · exact both m q hm x y hxy cross' hx hy
      · exact one m q hm x y hxy cross' hx (unbordered y hy)
    · by_cases hy : ∃ i : Fin m, 0 < i.val ∧ cor y y i = true
      · have reverse : ∃ i, cor y x i = true ∨ cor x y i = true := by
          obtain ⟨i, hi⟩ := cross'
          exact ⟨i, hi.symm⟩
        obtain ⟨Y, X, h⟩ := one m q hm y x hxy.symm reverse hy (unbordered x hx)
        exact ⟨X, Y, by simpa [ex, corMat] using congrArg ex h⟩
      · exact neither m q hm x y hxy cross' (unbordered x hx) (unbordered y hy)
  obtain ⟨X, Y, profiles⟩ := existsNew
  let recode (a : Bool) (i : Fin m) := if a then Y i else X i
  have sameCor (a b : Bool) (i : Fin m) :
      cor (recode a) (recode b) i = cor (f a) (f b) i := by
    cases a <;> cases b
    · exact congrFun (congrArg Prod.fst profiles) i
    · exact congrFun (congrArg (fun M => M.2.1) profiles) i
    · exact congrFun (congrArg (fun M => M.2.2.1) profiles) i
    · exact congrFun (congrArg (fun M => M.2.2.2) profiles) i
  rw [OMA.R_oeis_a152139_R1.count_ways]
  apply Finset.card_pos.mpr
  let g (p : Bool × Fin m) := recode p.1 p.2
  refine ⟨g, ?_⟩
  change g ∈ Finset.univ.filter (fun f : (Bool × Fin m) → Fin 4 =>
    (∀ s ∈ R, ∀ j k : Fin m, k.val = s.2.2.val + j.val → f (s.1, k) = f (s.2.1, j)) ∧
    (∀ s ∈ (Finset.univ \ R).toList, ¬ (∀ j k : Fin m,
      k.val = s.2.2.val + j.val → f (s.1, k) = f (s.2.1, j))))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have new (a b : Bool) (i : Fin m) :
      (∀ j k : Fin m, k.val = i.val + j.val → g (a, k) = g (b, j)) ↔ (a, b, i) ∈ R := by
    rw [← old a b i, ← sameCor a b i, cor, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, i⟩ hs
    exact (new a b i).mpr hs
  · rintro ⟨a, b, i⟩ hs bad
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hs)).2 ((new a b i).mp bad)

end OMA.R_oeis_a152139_R1_H2_R1
