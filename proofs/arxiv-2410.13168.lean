import OMAStatements.S_arxiv_2410_13168

/-!
Source: Leo Yoshioka, On hidden face contributions of configuration space
integrals for long embeddings, Lemma 2.43 in arXiv:2410.13168v3,
https://arxiv.org/abs/2410.13168, https://doi.org/10.48550/arXiv.2410.13168.
The author's primary abstract reports acceptance in Journal of Topology
(refereed acceptance reported; final publication DOI not separately verified).
The numerical invariant definitions and formula are credited to the source.
This independent integer-polynomial normalization proves the whole registered
degree identity, not the configuration-space cochain-map theorem. All Lean is
newly authored; no external target code or other agent mathematical note used.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_13168.main := by
  intro W B D S _ _ _ _ Γ n j
  unfold OMA.S_arxiv_2410_13168.ConnectedPlainGraph.degree
    OMA.S_arxiv_2410_13168.ConnectedPlainGraph.order
    OMA.S_arxiv_2410_13168.ConnectedPlainGraph.firstBetti
    OMA.S_arxiv_2410_13168.ConnectedPlainGraph.defect
  ring
