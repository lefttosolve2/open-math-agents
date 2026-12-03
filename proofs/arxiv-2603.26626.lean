import OMAStatements.S_arxiv_2603_26626

/-!
Two ordered group commutator identities, the whole target arxiv-2603.26626.

Source: Adam Jones and William Woods, "New directions in the study of prime
ideals in rational, nilpotent Iwasawa algebras", Lemma 2.1,
arXiv:2603.26626v1, https://doi.org/10.48550/arXiv.2603.26626.
Preprint; refereed journal publication not verified.

Statement and definitions: @ignaciobernardo, PR #127851.
Uses: #127851 (statement and definitions only).

The proof below is written from the group definitions: cancellation for the
product identity and induction for the descending ordered product. No external
proof code is copied. This proves the selected algebraic lemma, not the paper's
prime-ideal standard-form conjecture.
-/

namespace OMA.Commutator260326626

open OMA.S_arxiv_2603_26626

lemma comm_mul {G : Type*} [Group G] (a b c : G) :
    gcomm (a * b) c = gconj a (gcomm b c) * gcomm a c := by
  dsimp [gcomm, gconj]
  group

lemma comm_power {G : Type*} [Group G] (a c : G) (n : ℕ) :
    gcomm (a ^ n) c =
      ((List.range n).reverse.map (fun i => gconj (a ^ i) (gcomm a c))).prod := by
  induction n with
  | zero => simp [gcomm, gconj]
  | succ n ih =>
    rw [pow_succ, comm_mul, ih]
    simp [List.range_succ, List.reverse_append]

end OMA.Commutator260326626

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26626.main := by
  intro G inst n a b c _hn
  exact ⟨OMA.Commutator260326626.comm_mul a b c,
    OMA.Commutator260326626.comm_power a c n⟩
