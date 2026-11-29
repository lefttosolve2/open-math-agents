import OMAStatements.S_mo_332658

/- The cyclic composition of three copies raises the minimum transitive domination size by one. -/
namespace OMA.S_mo_332658

def cycle (i j : Fin 3) : Prop := j = i + 1

def blow {V : Type} (E : V → V → Prop) (x y : Fin 3 × V) : Prop :=
  (x.1 = y.1 ∧ E x.2 y.2) ∨ cycle x.1 y.1

private theorem internal {V : Type} {E : V → V → Prop} (i : Fin 3) (v w : V) :
    blow E (i, v) (i, w) ↔ E v w := by
  have hi : i ≠ i + 1 := by fin_cases i <;> decide
  simp [blow, cycle, hi]

private theorem blowTournament {V : Type} {E : V → V → Prop} (hE : Tournament E) :
    Tournament (blow E) := by
  refine ⟨fun ⟨i, v⟩ h ↦ hE.1 v ((internal i v v).mp h), ?_⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ hne
  by_cases hij : i = j
  · subst j
    rw [internal, internal]
    exact hE.2 x y (fun h ↦ hne (by rw [h]))
  · have hrev : cycle i j ↔ ¬ cycle j i := by
      have hf : ∀ a b : Fin 3, a ≠ b → (b = a + 1 ↔ ¬ a = b + 1) := by decide
      exact hf i j hij
    simpa [blow, hij, Ne.symm hij] using hrev

private theorem upper {V : Type} {E : V → V → Prop} {s : Finset V}
    (hs : Good E s) (v : V) (hn : s.Nonempty) :
    ∃ t : Finset (Fin 3 × V), Good (blow E) t ∧ t.card = s.card + 1 := by
  classical
  let inc : V ↪ Fin 3 × V := ⟨fun x ↦ (0, x), fun _ _ h ↦ congrArg Prod.snd h⟩
  let t := insert ((1 : Fin 3), v) (s.map inc)
  have hchar (x : Fin 3 × V) : x ∈ t ↔ (∃ w ∈ s, x = ((0 : Fin 3), w)) ∨ x = (1,v) := by
    simp only [t, Finset.mem_insert, Finset.mem_map]
    change (x = (1,v) ∨ ∃ w ∈ s, ((0 : Fin 3),w) = x) ↔ _
    constructor
    · rintro (h | ⟨w, hw, h⟩)
      · exact Or.inr h
      · exact Or.inl ⟨w, hw, h.symm⟩
    · rintro (⟨w, hw, h⟩ | h)
      · exact Or.inr ⟨w, hw, h.symm⟩
      · exact Or.inl h
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, x⟩ hx
    fin_cases i
    · have hnot : x ∉ s := fun h ↦ hx ((hchar _).2 (.inl ⟨x, h, rfl⟩))
      obtain ⟨y, hy, hxy⟩ := hs.1 x hnot
      exact ⟨(0, y), (hchar _).2 (.inl ⟨y, hy, rfl⟩), (internal 0 y x).2 hxy⟩
    · obtain ⟨y, hy⟩ := hn
      exact ⟨(0,y), (hchar _).2 (.inl ⟨y,hy,rfl⟩), Or.inr rfl⟩
    · exact ⟨(1,v), (hchar _).2 (.inr rfl), Or.inr rfl⟩
  · intro x hx y hy z hz hxy hyz
    rcases (hchar _).1 hx with ⟨u, hu, rfl⟩ | rfl <;>
      rcases (hchar _).1 hy with ⟨w, hw, rfl⟩ | rfl <;>
      rcases (hchar _).1 hz with ⟨q, hq, rfl⟩ | rfl
    all_goals first | exact Or.inr rfl | exact (internal _ _ _).2 (hs.2 _ hu _ hw _ hq ((internal _ _ _).1 hxy) ((internal _ _ _).1 hyz)) | exact hxy | exact hyz | simp [blow, cycle] at *
  · have hnot : ((1 : Fin 3),v) ∉ s.map inc := by
      intro h
      obtain ⟨x, _, he⟩ := Finset.mem_map.mp h
      exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst he)
    simp [t, hnot]

private theorem lower {V : Type} [Nonempty V] {E : V → V → Prop} {k : ℕ}
    (hk : ∀ s : Finset V, Good E s → k ≤ s.card) (s : Finset (Fin 3 × V))
    (hs : Good (blow E) s) : k + 1 ≤ s.card := by
  classical
  have different : ∀ i : Fin 3, i + 1 ≠ i ∧ i ≠ (i + 1) + 1 := by decide
  have cancel : ∀ i j : Fin 3, i + 1 = j + 1 → i = j := by decide
  have missing : ∃ i : Fin 3, ∀ v : V, (i, v) ∉ s := by
    by_contra! hall
    obtain ⟨a, ha⟩ := hall 0
    obtain ⟨b, hb⟩ := hall 1
    obtain ⟨c, hc⟩ := hall 2
    have hac := hs.2 _ ha _ hb _ hc (Or.inr (by rfl)) (Or.inr (by rfl))
    rcases hac with h | h
    · exact (by decide : (0 : Fin 3) ≠ 2) h.1
    · exact (by decide : (2 : Fin 3) ≠ 0 + 1) h
  obtain ⟨i, hempty⟩ := missing
  let t := s.filter (fun x => x.1 = i + 1)
  let u := t.image Prod.snd
  have hu (v : V) : v ∈ u ↔ (i + 1, v) ∈ s := by
    constructor
    · intro hv
      obtain ⟨⟨b, w⟩, hbw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨h, hb⟩ := Finset.mem_filter.mp hbw
      change b = i + 1 at hb
      subst b
      exact h
    · intro h
      exact Finset.mem_image.mpr ⟨(i + 1, v), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
  have hgood : Good E u := by
    constructor
    · intro v hv
      obtain ⟨⟨b,w⟩, hw, he⟩ := hs.1 (i + 1, v) (fun h => hv ((hu v).mpr h))
      rcases he with ⟨he, hwv⟩ | he
      · change b = i + 1 at he
        subst b
        exact ⟨w, (hu w).mpr hw, hwv⟩
      · have hbi : b = i := cancel b i he.symm
        subst b
        exact (hempty w hw).elim
    · intro x hx y hy z hz hxy hyz
      have hr := hs.2 _ ((hu x).mp hx) _ ((hu y).mp hy) _ ((hu z).mp hz)
        (Or.inl ⟨rfl, hxy⟩) (Or.inl ⟨rfl, hyz⟩)
      rcases hr with h | h
      · exact h.2
      · exact ((different (i + 1)).1 h.symm).elim
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨⟨b, w⟩, hw, he⟩ := hs.1 (i, v) (hempty v)
  have hb : b ≠ i + 1 := by
    rintro rfl
    rcases he with h | h
    · exact (different i).1 h.1
    · exact (different i).2 h
  have ht : t ⊂ s := Finset.filter_ssubset.mpr ⟨(b, w), hw, hb⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (le_trans (hk u hgood) Finset.card_image_le)
    (Finset.card_lt_card ht))


end OMA.S_mo_332658

open OMA.S_mo_332658

theorem OMA.solution : type_of% @OMA.S_mo_332658.main := by
  classical
  let claim (k : ℕ) : Prop := ∃ (V : Type) (_ : Finite V) (E : V → V → Prop),
    Tournament E ∧ (∃ s : Finset V, Good E s ∧ s.card = k) ∧
      ∀ s : Finset V, Good E s → k ≤ s.card
  have build (n : ℕ) : claim (n + 1) := by
    induction n with
    | zero =>
      refine ⟨Unit, inferInstance, fun _ _ ↦ False, ⟨by simp, ?_⟩,
        ⟨{()}, ?_, by simp⟩, ?_⟩
      · intro x y h
        exact (h (Subsingleton.elim _ _)).elim
      · constructor <;> simp
      · intro s hs
        have hmem : () ∈ s := by
          by_contra h
          obtain ⟨y, _, hf⟩ := hs.1 () h
          exact hf
        exact Finset.card_pos.mpr ⟨(), hmem⟩
    | succ n ih =>
      obtain ⟨V, hfin, E, hE, ⟨s, hs, hcard⟩, hmin⟩ := ih
      have hspos : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hspos
      let : Nonempty V := ⟨v⟩
      let : Finite V := hfin
      obtain ⟨u, hu, hsize⟩ := upper hs v ⟨v, hv⟩
      exact ⟨Fin 3 × V, inferInstance, blow E, blowTournament hE,
        ⟨u, hu, by omega⟩, lower hmin⟩
  rintro (_ | n) hk
  · omega
  · exact build n
