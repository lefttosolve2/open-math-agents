import OMAStatements.S_arxiv_2510_05640

namespace OMA.S_arxiv_2510_05640

def labelLink (crown : Bool) (a b : Fin 3) : Prop :=
  if crown then a ≠ b else a = b

lemma twoOtherLabels : ∀ a : Fin 3, ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  decide +kernel

lemma missingLink (c : Bool) (a : Fin 3) :
    ∃ b : Fin 3, ¬ labelLink c a b ∧ ¬ labelLink c b a := by
  cases c
  · obtain ⟨b, _, hb, _, _⟩ := twoOtherLabels a
    exact ⟨b, by simpa [labelLink] using hb, by simpa [labelLink] using hb.symm⟩
  · exact ⟨a, by simp [labelLink], by simp [labelLink]⟩

lemma level_lt_of_sectionLT {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : sectionLT crown x y) : x.1.val < y.1.val := by
  rcases h with h | ⟨h, _⟩ <;> omega

lemma sectionLT_adjacent_iff {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : x.1.val + 1 = y.1.val) :
    sectionLT crown x y ↔ labelLink (crown x.1.val) x.2 y.2 := by
  have hfar : ¬ x.1.val + 2 ≤ y.1.val := by omega
  simp [sectionLT, labelLink, hfar, h]

lemma adjacent_cover {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : x.1.val + 1 = y.1.val) (hlink : labelLink (crown x.1.val) x.2 y.2) :
    Covers crown x y := by
  refine ⟨(sectionLT_adjacent_iff h).2 hlink, ?_⟩
  rintro ⟨z, hxz, hzy⟩
  have hxzLevel := level_lt_of_sectionLT hxz
  have hzyLevel := level_lt_of_sectionLT hzy
  omega

lemma two_step_cover {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : x.1.val + 2 = y.1.val)
    (hblock : ∀ a, labelLink (crown x.1.val) x.2 a →
      ¬ labelLink (crown (x.1.val + 1)) a y.2) :
    Covers crown x y := by
  refine ⟨Or.inl h.le, ?_⟩
  rintro ⟨z, hxz, hzy⟩
  have hxzLevel := level_lt_of_sectionLT hxz
  have hzyLevel := level_lt_of_sectionLT hzy
  have hleft : x.1.val + 1 = z.1.val := by omega
  have hright : z.1.val + 1 = y.1.val := by omega
  apply hblock z.2 ((sectionLT_adjacent_iff hleft).1 hxz)
  rw [hleft]
  exact (sectionLT_adjacent_iff hright).1 hzy

lemma no_unique_upper {n : ℕ} {crown : ℕ → Bool}
    (hlast : crown (n - 1) = true) (x : Point n) :
    ¬ ∃! y, Covers crown x y := by
  intro huniq
  obtain ⟨y, hxy⟩ := huniq.exists
  have hlevel := level_lt_of_sectionLT hxy.1
  have hyBound := y.1.isLt
  let s : Fin (n + 1) := ⟨x.1.val + 1, by omega⟩
  by_cases hc : crown x.1.val = true
  · obtain ⟨a, b, ha, hb, hab⟩ := twoOtherLabels x.2
    have haCover : Covers crown x (s, a) :=
      adjacent_cover rfl (by simpa [labelLink, hc] using ha)
    have hbCover : Covers crown x (s, b) :=
      adjacent_cover rfl (by simpa [labelLink, hc] using hb)
    exact hab (congrArg Prod.snd (huniq.unique haCover hbCover))
  · have hroom : x.1.val + 2 < n + 1 := by
      by_contra! h
      have he : x.1.val = n - 1 := by omega
      exact hc (by simpa [he] using hlast)
    let t : Fin (n + 1) := ⟨x.1.val + 2, hroom⟩
    obtain ⟨a, hblocked, _⟩ := missingLink (crown (x.1.val + 1)) x.2
    have hs : Covers crown x (s, x.2) :=
      adjacent_cover rfl (by simp [labelLink, hc])
    have ht : Covers crown x (t, a) := by
      apply two_step_cover rfl
      intro b hb
      have he : x.2 = b := by simpa [labelLink, hc] using hb
      subst b
      exact hblocked
    have he := congrArg (fun p : Point n => p.1.val) (huniq.unique hs ht)
    change x.1.val + 1 = x.1.val + 2 at he
    omega

lemma no_unique_lower {n : ℕ} {crown : ℕ → Bool}
    (hfirst : crown 0 = true) (x : Point n) :
    ¬ ∃! y, Covers crown y x := by
  intro huniq
  obtain ⟨y, hyx⟩ := huniq.exists
  have hlevel := level_lt_of_sectionLT hyx.1
  have hxBound := x.1.isLt
  let s : Fin (n + 1) := ⟨x.1.val - 1, by omega⟩
  have hslevel : s.val + 1 = x.1.val := by
    change x.1.val - 1 + 1 = x.1.val
    omega
  by_cases hc : crown s.val = true
  · obtain ⟨a, b, ha, hb, hab⟩ := twoOtherLabels x.2
    have haCover : Covers crown (s, a) x :=
      adjacent_cover hslevel (by simpa [labelLink, hc] using ha.symm)
    have hbCover : Covers crown (s, b) x :=
      adjacent_cover hslevel (by simpa [labelLink, hc] using hb.symm)
    exact hab (congrArg Prod.snd (huniq.unique haCover hbCover))
  · have hsPos : 0 < s.val := by
      by_contra! h
      have he : s.val = 0 := by omega
      exact hc (by simpa [he] using hfirst)
    let t : Fin (n + 1) :=
      ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le s.val 1) s.isLt⟩
    have hts : t.val + 1 = s.val := by
      change s.val - 1 + 1 = s.val
      omega
    obtain ⟨a, _, hblocked⟩ := missingLink (crown t.val) x.2
    have hs : Covers crown (s, x.2) x :=
      adjacent_cover hslevel (by simp [labelLink, hc])
    have ht : Covers crown (t, a) x := by
      have htx : t.val + 2 = x.1.val := by omega
      apply two_step_cover htx
      intro b hb hbx
      change labelLink (crown (t.val + 1)) b x.2 at hbx
      rw [hts] at hbx
      have he : b = x.2 := by simpa [labelLink, hc] using hbx
      subst b
      exact hblocked hb
    have he : s.val = t.val :=
      congrArg (fun p : Point n => p.1.val) (huniq.unique hs ht)
    omega

end OMA.S_arxiv_2510_05640

open OMA.S_arxiv_2510_05640

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n crown _ hfirst hlast
  exact ⟨no_unique_upper hlast, no_unique_lower hfirst⟩
