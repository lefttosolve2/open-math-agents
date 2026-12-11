import Mathlib

/-!
# A question of braid words

Source: Thomas Gobet, https://mathoverflow.net/questions/217529/a-question-of-braid-words
Credit: @jjeongssu2240-dev
-/

namespace OMA.S_mo_217529

variable {S : Type*}

def alternatingWord (s t : S) : ℕ → FreeGroup S
  | 0 => 1
  | m + 1 => FreeGroup.of s * alternatingWord t s m

/-- A zero Coxeter entry gives the trivial relator, hence imposes no braid relation. -/
def braidRelators (M : CoxeterMatrix S) : Set (FreeGroup S) :=
  Set.range fun p : S × S =>
    alternatingWord p.1 p.2 (M p.1 p.2) * (alternatingWord p.2 p.1 (M p.1 p.2))⁻¹

abbrev ArtinGroup (M : CoxeterMatrix S) := PresentedGroup (braidRelators M)

/-- Each letter consists of a generator index and a sign. True stands for exponent 1. -/
def wordValue (M : CoxeterMatrix S) (w : List (S × Bool)) : ArtinGroup M :=
  (w.map fun p =>
    let g : ArtinGroup M := PresentedGroup.of p.1
    if p.2 then g else g⁻¹).prod

/-- A word is reduced if no shorter signed word represents the same element. -/
def IsReduced (M : CoxeterMatrix S) (w : List (S × Bool)) : Prop :=
  ∀ v : List (S × Bool), wordValue M v = wordValue M w → w.length ≤ v.length

theorem main (n : ℕ) (M : CoxeterMatrix (Fin n)) (w v : List (Fin n × Bool))
    (hIndex : w.map Prod.fst = v.map Prod.fst)
    (hValue : wordValue M w = wordValue M v)
    (hw : IsReduced M w) (hv : IsReduced M v) :
    w.map Prod.snd = v.map Prod.snd := by
  sorry

end OMA.S_mo_217529
