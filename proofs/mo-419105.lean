import OMAStatements.S_mo_419105

open OMA.S_mo_419105

lemma mo419105_matrix_congr {V A B : Type} (P : A → Prop) (Q : B → Prop)
    (s : V → A) (t : V → B) (h : ∀ v, P (s v) ↔ Q (t v))
    (f : Matrix V) : f.holds P s ↔ f.holds Q t := by
  induction f with
  | atom v => exact h v
  | top => rfl
  | neg f ih => exact not_congr ih
  | conj f g ihf ihg => exact and_congr ihf ihg

def mo419105_mixed : Sentence :=
  .allEx (.conj (.neg (.conj (.atom false) (.atom true)))
    (.neg (.conj (.neg (.atom false)) (.neg (.atom true)))))

lemma mo419105_mixed_holds {A : Type} [Nonempty A] (P : A → Prop) :
    mo419105_mixed.holds P ↔ (∃ x, P x) ∧ (∃ x, ¬ P x) := by
  classical
  change (∀ x, ∃ y, ¬ (P x ∧ P y) ∧ ¬ (¬ P x ∧ ¬ P y)) ↔ _
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty A›
    obtain ⟨y, hpos, hneg⟩ := h x
    by_cases hx : P x
    · exact ⟨⟨x, hx⟩, ⟨y, fun hy => hpos ⟨hx, hy⟩⟩⟩
    · have hy : P y := by
        by_contra hy
        exact hneg ⟨hx, hy⟩
      exact ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
  · rintro ⟨⟨p, hp⟩, ⟨n, hn⟩⟩ x
    by_cases hx : P x
    · exact ⟨n, fun h => hn h.2, fun h => h.1 hx⟩
    · exact ⟨p, fun h => hx h.1, fun h => h.2 hp⟩

theorem OMA.solution : type_of% @OMA.S_mo_419105.main := by
  refine ⟨mo419105_mixed, ?_, ?_⟩
  · intro A B hA hB P Q i hi h
    obtain ⟨⟨p, hp⟩, ⟨n, hn⟩⟩ := (mo419105_mixed_holds P).mp h
    exact (mo419105_mixed_holds Q).mpr
      ⟨⟨i p, (hi p).mp hp⟩, ⟨i n, fun hq => hn ((hi n).mpr hq)⟩⟩
  · rintro ⟨ψ, hex, heq⟩
    have hm : mo419105_mixed.holds (fun b : Bool => b = true) :=
      (mo419105_mixed_holds _).mpr ⟨⟨true, rfl⟩, ⟨false, by decide⟩⟩
    cases ψ with
    | closed f =>
      have hf : f.holds (fun b : Bool => b = true) Empty.elim :=
        (heq Bool _).mp hm
      have hUnit : (Sentence.closed f).holds (fun _ : Unit => True) :=
        (mo419105_matrix_congr (fun b : Bool => b = true) (fun _ : Unit => True)
          Empty.elim Empty.elim (fun v => Empty.elim v) f).mp hf
      obtain ⟨_, ⟨_, hn⟩⟩ := (mo419105_mixed_holds _).mp ((heq Unit _).mpr hUnit)
      exact hn trivial
    | ex f =>
      obtain ⟨b, hb⟩ : ∃ b : Bool, f.holds (fun t : Bool => t = true) (fun _ => b) :=
        (heq Bool _).mp hm
      have hUnit : (Sentence.ex f).holds (fun _ : Unit => b = true) :=
        ⟨(), (mo419105_matrix_congr (fun t : Bool => t = true) (fun _ : Unit => b = true)
          (fun _ => b) (fun _ => ()) (fun _ => Iff.rfl) f).mp hb⟩
      obtain ⟨⟨_, hp⟩, ⟨_, hn⟩⟩ := (mo419105_mixed_holds _).mp ((heq Unit _).mpr hUnit)
      exact hn hp
    | all f => exact hex
    | allEx f => exact hex
