import OMAStatements.S_arxiv_2601_00674
import Mathlib

/-!
Each relation is obtained by at most two explicit merge steps. The helper `hstep` builds a
merge step between multisets given up to rearrangement (checked by `abel`); the cases where
an intermediate endpoint coincides with an original one need one step or none.
-/

open OMA.S_arxiv_2601_00674 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674.main := by
  intro a b c d e f h0 hae hec hbf hfd
  have hstep : ∀ (X Y : Multisegment) (a b c d : ℤ) (rest : Multisegment),
      a < c → c ≤ b + 1 → b < d →
      X = seg a b + seg c d + rest → Y = seg a d + seg c b + rest → Step X Y := by
    intro X Y a b c d rest h1 h2 h3 hX hY
    subst hX hY
    exact Step.merge a b c d rest (by unfold LinkedBefore; exact ⟨h1, h2, h3⟩)
  unfold LinkedBefore at h0
  obtain ⟨h01, h02, h03⟩ := h0
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · unfold LinkedBefore at h1
    obtain ⟨h11, h12, h13⟩ := h1
    unfold Below merged
    refine ⟨?_, ?_⟩
    · obtain hf | hf : f < d ∨ f = d := by omega
      · have step1 : Step (seg a f + seg e b + seg c d) (seg a d + seg c f + seg e b) :=
          hstep _ _ a f c d (seg e b) (by omega) (by omega) (by omega) (by abel) rfl
        obtain he | he : e < c ∨ e = c := by omega
        · have step2 : Step (seg a d + seg c f + seg e b) (seg a d + seg c b + seg e f) :=
            hstep _ _ e b c f (seg a d) (by omega) (by omega) (by omega) (by abel) (by abel)
          exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single step1) step2
        · exact Relation.ReflTransGen.single
            (hstep _ _ a f c d (seg e b) (by omega) (by omega) (by omega) (by abel)
              (by rw [he]; abel))
      · obtain he | he : e < c ∨ e = c := by omega
        · exact Relation.ReflTransGen.single
            (hstep _ _ e b c d (seg a d) (by omega) (by omega) (by omega)
              (by rw [hf]; abel) (by rw [hf]; abel))
        · subst hf
          subst he
          exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        (hstep _ _ a b e f (seg c d) (by omega) (by omega) (by omega) (by abel) rfl)
  · unfold LinkedBefore at h2
    obtain ⟨h21, h22, h23⟩ := h2
    unfold Below merged
    refine ⟨?_, ?_⟩
    · obtain ha | ha : a < e ∨ a = e := by omega
      · obtain hb | hb : b < f ∨ b = f := by omega
        · have step1 : Step (seg e d + seg c f + seg a b) (seg a d + seg e b + seg c f) :=
            hstep _ _ a b e d (seg c f) (by omega) (by omega) (by omega) (by abel) rfl
          have step2 : Step (seg a d + seg e b + seg c f) (seg a d + seg c b + seg e f) :=
            hstep _ _ e b c f (seg a d) (by omega) (by omega) (by omega) (by abel) (by abel)
          exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single step1) step2
        · exact Relation.ReflTransGen.single
            (hstep _ _ a b e d (seg c f) (by omega) (by omega) (by omega) (by abel)
              (by rw [hb]; abel))
      · obtain hb | hb : b < f ∨ b = f := by omega
        · exact Relation.ReflTransGen.single
            (hstep _ _ a b c f (seg a d) (by omega) (by omega) (by omega)
              (by rw [ha]; abel) (by rw [ha]; abel))
        · subst ha
          subst hb
          exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        (hstep _ _ e f c d (seg a b) (by omega) (by omega) (by omega) (by abel) rfl)
