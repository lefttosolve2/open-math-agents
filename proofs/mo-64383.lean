import OMAStatements.S_mo_64383
import Mathlib

open OMA.S_mo_64383

private lemma hasPath_of_closed {V : Type*} (E : V → V → Prop) {s : V} {T : Set V}
    (hs : s ∈ T) (hclosed : ∀ v ∈ T, ∃ w ∈ T, E v w) :
    HasPath E s T := by
  choose next hnext_mem hnext_E using hclosed
  let p : ℕ → T := Nat.rec ⟨s, hs⟩ (fun _ cur => ⟨next cur.1 cur.2, hnext_mem cur.1 cur.2⟩)
  refine ⟨fun i => (p i).1, rfl, fun i => hnext_E (p i).1 (p i).2, fun i => (p i).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_64383.main := by
  intro V N
  constructor
  · rintro ⟨s, E, hserial, hN⟩
    refine ⟨?_, s, ?_⟩
    · intro X hX Y hXY
      rw [hN] at hX ⊢
      obtain ⟨p, hp0, hpE, hpX⟩ := hX
      exact ⟨p, hp0, hpE, fun i => hXY (hpX i)⟩
    · have hdead : ∀ U : Rejected N s, ∃ v ∈ U.val, ∀ w ∈ U.val, ¬ E v w := by
        intro U
        by_contra hno
        push Not at hno
        have hp : HasPath E s U.val := hasPath_of_closed E U.2.1 hno
        exact U.2.2 ((hN U.val).mpr hp)
      choose c hc_mem hc_dead using hdead
      have hnot_forb : ∀ v w, E v w → w ∉ forbidden c v := by
        rintro v w hEvw ⟨U, rfl, hwU⟩
        exact hc_dead U w hwU hEvw
      refine ⟨c, hc_mem, ?_, ?_⟩
      · intro v
        obtain ⟨w, hEvw⟩ := hserial v
        exact ⟨w, hnot_forb v w hEvw⟩
      · intro X hX
        obtain ⟨p, hp0, hpE, hpX⟩ := (hN X).mp hX
        refine ⟨Set.range p, ?_, ⟨0, hp0⟩, ?_⟩
        · rintro _ ⟨i, rfl⟩; exact hpX i
        · rintro _ ⟨i, rfl⟩
          exact ⟨p (i + 1), ⟨i + 1, rfl⟩, hnot_forb (p i) (p (i + 1)) (hpE i)⟩
  · rintro ⟨hup, s, c, hc_mem, hserial, hT⟩
    let E : V → V → Prop := fun v w => w ∉ forbidden c v
    refine ⟨s, E, hserial, fun X => ⟨?_, ?_⟩⟩
    · intro hX
      obtain ⟨T, hTX, hsT, hclosed⟩ := hT X hX
      obtain ⟨p, hp0, hpE, hpT⟩ := hasPath_of_closed E hsT hclosed
      exact ⟨p, hp0, hpE, fun i => hTX (hpT i)⟩
    · rintro ⟨p, hp0, hpE, hpX⟩
      by_contra hX_not
      have hrange_sub : Set.range p ⊆ X := by rintro _ ⟨i, rfl⟩; exact hpX i
      have hrange_not : Set.range p ∉ N := fun hmem => hX_not (hup _ hmem X hrange_sub)
      let U : Rejected N s := ⟨Set.range p, ⟨0, hp0⟩, hrange_not⟩
      obtain ⟨i, hi⟩ := hc_mem U
      exact hpE i ⟨U, hi.symm, ⟨i + 1, rfl⟩⟩
