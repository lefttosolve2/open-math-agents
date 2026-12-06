import OMAStatements.S_mo_76657
import Mathlib
open OMA.S_mo_76657
lemma choose_sign {n : Nat} {B : Triple n → Sign → Bool} (h : ∀ t, ∃ s, B t s = true) : ∃ g : Triple n → Sign, ∀ t, B t (g t) = true := by
  classical
  let g : Triple n → Sign := fun t => Classical.choose (h t)
  exact ⟨g, fun t => Classical.choose_spec (h t)⟩
lemma onehot_unique {n : Nat} {B : Triple n → Sign → Bool} (h : ∀ t s r, s ≠ r → B t s = false ∨ B t r = false) {t : Triple n} {s r : Sign} (hs : B t s = true) (hr : B t r = true) : s = r := by
  by_contra hn
  obtain hfalse | hfalse := h t s r hn
  · rw [hs] at hfalse; contradiction
  · rw [hr] at hfalse; contradiction
 theorem OMA.solution : type_of% @OMA.S_mo_76657.main := by
  classical
  intro n rank f
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨g, hg⟩ := choose_sign hB.1
    refine ⟨g, ?_, ?_, ?_⟩
    · intro t s hfs
      exact (onehot_unique hB.2.1 (hB.2.2.1 t s hfs) (hg t)).symm
    · intro k a b c d hak hbk hck hdk
      let p : Fin 6 → Sign := fun i => g (slots k a b c d i)
      by_contra hp
      obtain ⟨i, hi⟩ := hB.2.2.2.1 k a b c d hak hbk hck hdk p hp
      have hh : B (slots k a b c d i) (g (slots k a b c d i)) = false := by simpa [p] using hi
      exact Bool.noConfusion (hh.symm.trans (hg _))
    · intro hr
      rcases hB.2.2.2.2 hr with ⟨hz, hs, ht, hn⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro a b c hab
        by_contra hv
        exact Bool.noConfusion ((hz a b c (g _) hab hv).symm.trans (hg _))
      · intro a b c
        by_contra hv
        have q := hs a b c (g (a,b,c)) (g (b,a,c)) hv
        rcases q with q | q <;> exact Bool.noConfusion (q.symm.trans (hg _))
      · intro a b c
        by_contra hv
        have q := ht a b c (g (a,b,c)) (g (a,c,b)) hv
        rcases q with q | q <;> exact Bool.noConfusion (q.symm.trans (hg _))
      · rcases hn with ⟨t, s, hs0, htrue⟩
        refine ⟨t, ?_⟩
        have hu := onehot_unique hB.2.1 htrue (hg t)
        simpa [hu] using hs0
  · rintro ⟨g, hg⟩
    let B : Triple n → Sign → Bool := fun t s => if g t = s then true else false
    refine ⟨B, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t; exact ⟨g t, by simp [B]⟩
    · intro t s r hne
      by_cases hs : g t = s
      · by_cases hr : g t = r
        · exact False.elim (hne (hs.symm.trans hr))
        · exact Or.inr (by simp [B, hr])
      · exact Or.inl (by simp [B, hs])
    · intro t s hfs
      simp [B, hg.1 t s hfs]
    · intro k a b c d hak hbk hck hdk p hp
      by_contra hn
      have he : ∀ i, g (slots k a b c d i) = p i := by
        intro i
        by_contra hi
        apply hn
        exact ⟨i, by simp [B, hi]⟩
      exact hp (by simpa [he] using hg.2.1 k a b c d hak hbk hck hdk)
    · intro hr
      have hh := hg.2.2 hr
      rcases hh with ⟨halt, hn⟩
      rcases halt with ⟨za, sw, sc⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b c s hrep hs0
        by_cases he : g (a,b,c) = s
        · exfalso
          apply hs0
          rw [← he]
          exact za a b c hrep
        · simp [B, he]
      · intro a b c s r hne
        by_cases hs : g (a,b,c) = s
        · by_cases hr' : g (b,a,c) = r
          · exfalso; apply hne; rw [← hs, ← hr']; exact sw a b c
          · exact Or.inr (by simp [B, hr'])
        · exact Or.inl (by simp [B, hs])
      · intro a b c s r hne
        by_cases hs : g (a,b,c) = s
        · by_cases hr' : g (a,c,b) = r
          · exfalso; apply hne; rw [← hs, ← hr']; exact sc a b c
          · exact Or.inr (by simp [B, hr'])
        · exact Or.inl (by simp [B, hs])
      · rcases hn with ⟨t, ht⟩
        exact ⟨t, g t, ht, by simp [B]⟩
