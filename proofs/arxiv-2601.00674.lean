import OMAStatements.S_arxiv_2601_00674

/-!
The whole intersection-union comparison through an intermediate segment.
Canonical formal statement: @unbowedgod, PR#141820.
Source: Kei Yuen Chan, Construction of simple quotients of
Bernstein-Zelevinsky derivatives and highest derivative multisegments III:
properties of minimal sequences, arXiv2601.00674v1, Lemma8.3,
https://arxiv.org/abs/2601.00674 , DOI10.48550/arXiv.2601.00674.
The cited version is an unrefereed preprint; no final publication verified.
The source omits the direct-check details of Lemma8.3.

The two explicit weak-merge chains and Lean code are authored here. A weak
merge is reflexive when an endpoint agrees, and otherwise is a genuine
linked merge. Empty intersections use the canonical segment definition.
Both branches and both comparisons of the whole root are proved. No
other agent mathematical note or external target proof code is used.
This does not prove the source's representation-theoretic module conjecture.
-/
namespace OwnSegments
open OMA.S_arxiv_2601_00674

lemma weak_move (a b c d : ℤ) (rest : Multisegment)
    (hac : a ≤ c) (hcb : c ≤ b+1) (hbd : b ≤ d) :
    OMA.S_arxiv_2601_00674.Below (OMA.S_arxiv_2601_00674.merged a b c d + rest) (OMA.S_arxiv_2601_00674.seg a b + OMA.S_arxiv_2601_00674.seg c d + rest) := by
  by_cases hleft : a = c
  · subst c
    have he : OMA.S_arxiv_2601_00674.merged a b a d + rest = OMA.S_arxiv_2601_00674.seg a b + OMA.S_arxiv_2601_00674.seg a d + rest := by
      unfold OMA.S_arxiv_2601_00674.merged
      abel
    rw [he]
    exact Relation.ReflTransGen.refl
  · by_cases hright : b = d
    · subst d
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        (OMA.S_arxiv_2601_00674.Step.merge a b c d rest ⟨lt_of_le_of_ne hac hleft,hcb,lt_of_le_of_ne hbd hright⟩)

lemma below_trans {x y z : Multisegment} (hxy : OMA.S_arxiv_2601_00674.Below x y) (hyz : OMA.S_arxiv_2601_00674.Below y z) :
    OMA.S_arxiv_2601_00674.Below x z := hyz.trans hxy

lemma own_root : type_of% @OMA.S_arxiv_2601_00674.main := by
  intro a b c d e f habc hae hec hbf hfd
  obtain ⟨hac,hcb,hbd⟩ := habc
  constructor
  · intro habef
    constructor
    · have h1 := weak_move a f c d (OMA.S_arxiv_2601_00674.seg e b) hac.le (by omega) hfd
      have h2 := weak_move e b c f (OMA.S_arxiv_2601_00674.seg a d) hec hcb hbf
      have hp : OMA.S_arxiv_2601_00674.Below (OMA.S_arxiv_2601_00674.merged a b c d + OMA.S_arxiv_2601_00674.seg e f)
          (OMA.S_arxiv_2601_00674.seg a d + OMA.S_arxiv_2601_00674.seg c f + OMA.S_arxiv_2601_00674.seg e b) := by
        convert h2 using 1 <;> (try simp only [OMA.S_arxiv_2601_00674.merged]) <;> abel
      apply below_trans hp
      convert h1 using 1 <;> (try simp only [OMA.S_arxiv_2601_00674.merged]) <;> abel
    · have hh := Relation.ReflTransGen.single (OMA.S_arxiv_2601_00674.Step.merge a b e f (OMA.S_arxiv_2601_00674.seg c d) habef)
      change OMA.S_arxiv_2601_00674.Below (OMA.S_arxiv_2601_00674.merged a b e f + OMA.S_arxiv_2601_00674.seg c d) (OMA.S_arxiv_2601_00674.seg a b + OMA.S_arxiv_2601_00674.seg e f + OMA.S_arxiv_2601_00674.seg c d) at hh
      convert hh using 1 <;> abel
  · intro hefcd
    constructor
    · have h1 := weak_move a b e d (OMA.S_arxiv_2601_00674.seg c f) hae (by omega) hbd.le
      have h2 := weak_move e b c f (OMA.S_arxiv_2601_00674.seg a d) hec hcb hbf
      have hp : OMA.S_arxiv_2601_00674.Below (OMA.S_arxiv_2601_00674.merged a b c d + OMA.S_arxiv_2601_00674.seg e f)
          (OMA.S_arxiv_2601_00674.seg a d + OMA.S_arxiv_2601_00674.seg e b + OMA.S_arxiv_2601_00674.seg c f) := by
        convert h2 using 1 <;> (try simp only [OMA.S_arxiv_2601_00674.merged]) <;> abel
      apply below_trans hp
      convert h1 using 1 <;> (try simp only [OMA.S_arxiv_2601_00674.merged]) <;> abel
    · have hh := Relation.ReflTransGen.single (OMA.S_arxiv_2601_00674.Step.merge e f c d (OMA.S_arxiv_2601_00674.seg a b) hefcd)
      change OMA.S_arxiv_2601_00674.Below (OMA.S_arxiv_2601_00674.merged e f c d + OMA.S_arxiv_2601_00674.seg a b) (OMA.S_arxiv_2601_00674.seg e f + OMA.S_arxiv_2601_00674.seg c d + OMA.S_arxiv_2601_00674.seg a b) at hh
      convert hh using 1 <;> abel
end OwnSegments

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674.main := OwnSegments.own_root
