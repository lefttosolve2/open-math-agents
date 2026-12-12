import OMAStatements.S_mo_115799

open OMA.S_mo_115799 CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_115799

variable {C : Type} [Category.{0} C] {X : C} {S : BinaryFan X X}
variable (H : IsLimit S) (b : Point X)

/-- A projection through which every arrow lifts cannot be constant
unless its codomain is terminal. -/
theorem nonconstant {A : C} (p : X ⟶ A) (nt : ¬Nonempty (IsTerminal A))
    (lift : ∀ {T : C} (a : T ⟶ A), ∃ u : T ⟶ X, u ≫ p = a) : p ≠ b.atObj X ≫ p := by
  intro he
  apply nt
  refine ⟨IsTerminal.ofUniqueHom (fun T => b.atObj T ≫ p) ?_⟩
  intro T a
  obtain ⟨u,rfl⟩ := lift a
  calc
    u ≫ p = u ≫ b.atObj X ≫ p := congrArg (u ≫ ·) he
    _ = _ := by rw [← Category.assoc, b.natural]

theorem recover (c : Candidate X) (hc : Proper c) : ∃ m, Test H b m := by
  obtain ⟨na,nb,⟨K⟩⟩ := hc
  let m : S.pt ⟶ X := BinaryFan.IsLimit.lift K (S.fst ≫ c.p) (S.snd ≫ c.q)
  have mp : m ≫ c.p = S.fst ≫ c.p := BinaryFan.IsLimit.lift_fst K _ _
  have mq : m ≫ c.q = S.snd ≫ c.q := BinaryFan.IsLimit.lift_snd K _ _
  let e := left H b m
  let f := right H b m
  have ep : e ≫ c.p = c.p := by
    unfold e left
    erw [Category.assoc, mp, ← Category.assoc, BinaryFan.IsLimit.lift_fst, Category.id_comp]
  have eq : e ≫ c.q = b.atObj X ≫ c.q := by
    unfold e left
    erw [Category.assoc, mq, ← Category.assoc, BinaryFan.IsLimit.lift_snd]
    rfl
  have fp : f ≫ c.p = b.atObj X ≫ c.p := by
    unfold f right
    erw [Category.assoc, mp, ← Category.assoc, BinaryFan.IsLimit.lift_fst]
    rfl
  have fq : f ≫ c.q = c.q := by
    unfold f right
    erw [Category.assoc, mq, ← Category.assoc, BinaryFan.IsLimit.lift_snd, Category.id_comp]
  have ext {T : C} {g h : T ⟶ X} (u : g ≫ c.p = h ≫ c.p) (v : g ≫ c.q = h ≫ c.q) :
      g = h := BinaryFan.IsLimit.hom_ext K u v
  have const {T : C} (u : T ⟶ X) {Y : C} (v : X ⟶ Y) :
      u ≫ b.atObj X ≫ v = b.atObj T ≫ v := by rw [← Category.assoc, b.natural]
  refine ⟨m, ?_⟩
  change e ≫ e = e ∧ f ≫ f = f ∧ e ≠ b.atObj X ≫ e ∧ f ≠ b.atObj X ≫ f ∧
    m ≫ e = S.fst ≫ e ∧ m ≫ f = S.snd ≫ f ∧ BinaryFan.IsLimit.lift H e f ≫ m = 𝟙 X
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ext <;> simp [ep, eq, const]
  · apply ext <;> simp [fp, fq, const]
  · intro z
    apply nonconstant b c.p na
      (fun a => ⟨BinaryFan.IsLimit.lift K a (b.atObj _ ≫ c.q), BinaryFan.IsLimit.lift_fst K _ _⟩)
    simpa [ep] using congrArg (· ≫ c.p) z
  · intro z
    apply nonconstant b c.q nb
      (fun a => ⟨BinaryFan.IsLimit.lift K (b.atObj _ ≫ c.p) a, BinaryFan.IsLimit.lift_snd K _ _⟩)
    simpa [fq] using congrArg (· ≫ c.q) z
  · apply ext
    · erw [Category.assoc m e, Category.assoc S.fst e, ep, mp]
    · erw [Category.assoc m e, Category.assoc S.fst e, eq, const, const]
      rfl
  · apply ext
    · erw [Category.assoc m f, Category.assoc S.snd f, fp, const, const]
      rfl
    · erw [Category.assoc m f, Category.assoc S.snd f, fq, mq]
  · apply ext
    · erw [Category.assoc, mp, ← Category.assoc, BinaryFan.IsLimit.lift_fst, ep, Category.id_comp]
    · erw [Category.assoc, mq, ← Category.assoc, BinaryFan.IsLimit.lift_snd, fq, Category.id_comp]

theorem nonterminal {e : X ⟶ X} (l : Split e) (h : e ≠ b.atObj X ≫ e) :
    ¬Nonempty (IsTerminal l.obj) := by
  rintro ⟨u⟩
  have k : l.proj = b.atObj X ≫ l.proj := u.hom_ext _ _
  apply h
  rw [← l.factor, ← Category.assoc, ← k]

theorem project {e : X ⟶ X} (l : Split e) (m a : S.pt ⟶ X) (h : m ≫ e = a ≫ e) :
    m ≫ l.proj = a ≫ l.proj := by
  have k : e ≫ l.proj = l.proj := by
    calc
      e ≫ l.proj = (l.proj ≫ l.inc) ≫ l.proj := congrArg (· ≫ l.proj) l.factor.symm
      _ = l.proj := by rw [Category.assoc, l.sectionEq, Category.comp_id]
  have u := congrArg (· ≫ l.proj) h
  simpa only [Category.assoc, k] using u

def assemble {e f : X ⟶ X} (l : Split e) (r : Split f) (m : S.pt ⟶ X)
    (hm : m ≫ e = S.fst ≫ e) (hn : m ≫ f = S.snd ≫ f)
    (hi : BinaryFan.IsLimit.lift H e f ≫ m = 𝟙 X) :
    IsLimit (BinaryFan.mk l.proj r.proj) := by
  have mp : m ≫ l.proj = S.fst ≫ l.proj := project l m S.fst hm
  have mq : m ≫ r.proj = S.snd ≫ r.proj := project r m S.snd hn
  refine BinaryFan.isLimitMk
    (fun t => BinaryFan.IsLimit.lift H (t.fst ≫ l.inc) (t.snd ≫ r.inc) ≫ m) ?_ ?_ ?_
  · intro t
    erw [Category.assoc, mp, ← Category.assoc, BinaryFan.IsLimit.lift_fst,
      Category.assoc, l.sectionEq, Category.comp_id]
  · intro t
    erw [Category.assoc, mq, ← Category.assoc, BinaryFan.IsLimit.lift_snd,
      Category.assoc, r.sectionEq, Category.comp_id]
  · intro t u h₁ h₂
    have k : u ≫ BinaryFan.IsLimit.lift H e f =
        BinaryFan.IsLimit.lift H (t.fst ≫ l.inc) (t.snd ≫ r.inc) := by
      apply BinaryFan.IsLimit.hom_ext H
      · erw [Category.assoc, BinaryFan.IsLimit.lift_fst, BinaryFan.IsLimit.lift_fst,
          ← h₁, Category.assoc, l.factor]
        rfl
      · erw [Category.assoc, BinaryFan.IsLimit.lift_snd, BinaryFan.IsLimit.lift_snd,
          ← h₂, Category.assoc, r.factor]
        rfl
    rw [← k, Category.assoc, hi, Category.comp_id]

theorem certifies (s : Splittings X) (m : S.pt ⟶ X) (h : Test H b m) :
    Proper (decode H b s m h) := by
  let l := s (left H b m) h.1
  let r := s (right H b m) h.2.1
  exact ⟨nonterminal b l h.2.2.1, nonterminal b r h.2.2.2.1,
    ⟨assemble H l r m h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩⟩

variable [DecidableEq (X ⟶ X)] [DecidableEq (S.pt ⟶ X)]

theorem sound (s : Splittings X) (ms : List (S.pt ⟶ X)) :
    ∀ c, search H b s ms = some c → Proper c := by
  induction ms with
  | nil => simp [search]
  | cons m ms ih =>
    intro c h
    by_cases ok : Test H b m
    · rw [search, dif_pos ok] at h
      cases Option.some.inj h
      exact certifies H b s m ok
    · rw [search, dif_neg ok] at h
      exact ih c h

theorem fails (s : Splittings X) (ms : List (S.pt ⟶ X)) :
    search H b s ms = none → ∀ m ∈ ms, ¬Test H b m := by
  induction ms with
  | nil => simp
  | cons a ms ih =>
    intro h m hm
    by_cases ok : Test H b a
    · rw [search, dif_pos ok] at h
      contradiction
    · rw [search, dif_neg ok] at h
      rcases List.mem_cons.mp hm with rfl|u
      · exact ok
      · exact ih h m u

end OMA.P_mo_115799

open OMA.P_mo_115799

theorem OMA.solution : type_of% @OMA.S_mo_115799.main := by
  intro C _ X S H b s
  constructor
  · constructor
    · rintro ⟨c,hc⟩
      exact recover H b c hc
    · rintro ⟨m,hm⟩
      exact ⟨_, certifies H b s m hm⟩
  · intro _ _ ms complete
    refine ⟨sound H b s ms, ?_, ?_⟩
    · rintro h ⟨c,hc⟩
      obtain ⟨m,hm⟩ := recover H b c hc
      exact fails H b s ms h m (complete m) hm
    · intro empty
      cases h : search H b s ms with
      | none => rfl
      | some c => exact (empty ⟨c, sound H b s ms c h⟩).elim
