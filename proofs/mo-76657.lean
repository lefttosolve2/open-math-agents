import OMAStatements.S_mo_76657

-- Credit: @icypeppers
namespace PartialSigns
open OMA.S_mo_76657

private def encode {n : ℕ} (g : Triple n → Sign) (t : Triple n) (s : Sign) : Bool :=
  decide (g t = s)

private theorem rank_iff {n : ℕ} (g : Triple n → Sign) :
    rankClauses (encode g) ↔ alternating g ∧ ∃ t, val (g t) ≠ 0 := by
  simp only [rankClauses, alternating, encode, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨diag, swap₁, swap₂, t, s, hs, he⟩
    refine ⟨⟨?_, ?_, ?_⟩, t, he.symm ▸ hs⟩
    · intro a b c h
      by_contra bad
      exact diag a b c _ h bad rfl
    · intro a b c
      by_contra bad
      exact (swap₁ a b c _ _ bad).elim (fun h => h rfl) (fun h => h rfl)
    · intro a b c
      by_contra bad
      exact (swap₂ a b c _ _ bad).elim (fun h => h rfl) (fun h => h rfl)
  · rintro ⟨⟨diag, swap₁, swap₂⟩, t, ht⟩
    refine ⟨?_, ?_, ?_, t, g t, ht, rfl⟩
    · rintro a b c s h bad rfl
      exact bad (diag a b c h)
    · intro a b c s r bad
      by_cases hs : g (a,b,c) = s
      · exact Or.inr fun hr => bad (hs ▸ hr ▸ swap₁ a b c)
      · exact Or.inl hs
    · intro a b c s r bad
      by_cases hs : g (a,b,c) = s
      · exact Or.inr fun hr => bad (hs ▸ hr ▸ swap₂ a b c)
      · exact Or.inl hs

private theorem encode_iff {n : ℕ} (rank : Bool) (f : Triple n → Option Sign)
    (g : Triple n → Sign) : sat rank f (encode g) ↔ extension rank f g := by
  classical
  simp only [sat, extension, rank_iff, encode, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, fixed, block, hr⟩
    refine ⟨fixed, ?_, hr⟩
    intro k a b c d ha hb hc hd
    by_contra bad
    obtain ⟨i, hi⟩ := block k a b c d ha hb hc hd _ bad
    exact hi rfl
  · rintro ⟨fixed, localGood, hr⟩
    refine ⟨fun t => ⟨g t, rfl⟩, ?_, fixed, ?_, hr⟩
    · intro t s r h
      by_cases hs : g t = s
      · exact Or.inr fun h' => h (hs.symm.trans h')
      · exact Or.inl hs
    · intro k a b c d ha hb hc hd p bad
      by_contra! same
      exact bad (funext same ▸ localGood k a b c d ha hb hc hd)

theorem one_hot {n : ℕ} (rank : Bool) (f : Triple n → Option Sign) :
    (∃ B, sat rank f B) ↔ ∃ g, extension rank f g := by
  classical
  constructor
  · rintro ⟨B, hB⟩
    choose g selected using hB.1
    have table : B = encode g := by
      funext t s
      by_cases hs : g t = s
      · subst s
        simpa [encode] using selected t
      · have off := (hB.2.1 t (g t) s hs).resolve_left (by simp [selected t])
        simpa [encode, hs] using off
    exact ⟨g, (encode_iff rank f g).mp (table ▸ hB)⟩
  · rintro ⟨g, hg⟩
    exact ⟨encode g, (encode_iff rank f g).mpr hg⟩

end PartialSigns

theorem OMA.solution : type_of% @OMA.S_mo_76657.main := @PartialSigns.one_hot
