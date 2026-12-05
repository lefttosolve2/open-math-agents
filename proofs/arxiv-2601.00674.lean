import OMAStatements.S_arxiv_2601_00674
import Mathlib

open OMA.S_arxiv_2601_00674

lemma OMA.step_aux {X Y : Multisegment} (p q r s : ℤ) (rest : Multisegment)
    (h : LinkedBefore p q r s) (hX : X = seg p q + seg r s + rest)
    (hY : Y = seg p s + seg r q + rest) : Step X Y := by
  subst hX
  subst hY
  exact Step.merge p q r s rest h

lemma OMA.rtg_of_eq {X Y : Multisegment} (h : X = Y) : Relation.ReflTransGen Step X Y := by
  subst h
  exact Relation.ReflTransGen.refl

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674.main := by
  intro a b c d e f hl hae hec hbf hfd
  have h1 : a < c := hl.1
  have h2 : c ≤ b + 1 := hl.2.1
  have h3 : b < d := hl.2.2
  unfold Below merged
  refine ⟨?_, ?_⟩
  · intro hl2
    have g1 : a < e := hl2.1
    have g2 : e ≤ b + 1 := hl2.2.1
    have g3 : b < f := hl2.2.2
    refine ⟨?_, ?_⟩
    · -- start seg a f + seg e b + seg c d, target seg a d + seg c b + seg e f
      rcases lt_or_eq_of_le hfd with hfd' | hfd'
      · rcases lt_or_eq_of_le hec with hec' | hec'
        · have sA : Step (seg a f + seg e b + seg c d) (seg a d + seg c f + seg e b) :=
            OMA.step_aux a f c d (seg e b) (by unfold LinkedBefore; omega) (by abel) (by abel)
          have sB : Step (seg a d + seg c f + seg e b) (seg a d + seg c b + seg e f) :=
            OMA.step_aux e b c f (seg a d) (by unfold LinkedBefore; omega) (by abel) (by abel)
          exact (Relation.ReflTransGen.single sA).tail sB
        · exact Relation.ReflTransGen.single
            (OMA.step_aux a f c d (seg e b) (by unfold LinkedBefore; omega) (by abel)
              (by subst hec'; abel))
      · rcases lt_or_eq_of_le hec with hec' | hec'
        · exact Relation.ReflTransGen.single
            (OMA.step_aux e b c d (seg a d) (by unfold LinkedBefore; omega)
              (by subst hfd'; abel) (by subst hfd'; abel))
        · exact OMA.rtg_of_eq (by subst hfd'; subst hec'; abel)
    · exact Relation.ReflTransGen.single
        (OMA.step_aux a b e f (seg c d) hl2 (by abel) (by abel))
  · intro hl3
    have k1 : e < c := hl3.1
    have k2 : c ≤ f + 1 := hl3.2.1
    have k3 : f < d := hl3.2.2
    refine ⟨?_, ?_⟩
    · -- start seg e d + seg c f + seg a b, target seg a d + seg c b + seg e f
      rcases lt_or_eq_of_le hae with hae' | hae'
      · rcases lt_or_eq_of_le hbf with hbf' | hbf'
        · have sA : Step (seg e d + seg c f + seg a b) (seg a d + seg e b + seg c f) :=
            OMA.step_aux a b e d (seg c f) (by unfold LinkedBefore; omega) (by abel) (by abel)
          have sB : Step (seg a d + seg e b + seg c f) (seg a d + seg c b + seg e f) :=
            OMA.step_aux e b c f (seg a d) (by unfold LinkedBefore; omega) (by abel) (by abel)
          exact (Relation.ReflTransGen.single sA).tail sB
        · exact Relation.ReflTransGen.single
            (OMA.step_aux a b e d (seg c f) (by unfold LinkedBefore; omega) (by abel)
              (by subst hbf'; abel))
      · rcases lt_or_eq_of_le hbf with hbf' | hbf'
        · exact Relation.ReflTransGen.single
            (OMA.step_aux a b c f (seg a d) (by unfold LinkedBefore; omega)
              (by subst hae'; abel) (by subst hae'; abel))
        · exact OMA.rtg_of_eq (by subst hae'; subst hbf'; abel)
    · exact Relation.ReflTransGen.single
        (OMA.step_aux e f c d (seg a b) hl3 (by abel) (by abel))
