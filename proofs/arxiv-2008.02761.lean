import OMAStatements.S_arxiv_2008_02761
import Mathlib

/-!
Choose a section `σ` of the surjection `π` and put `Q y z = fibreMass π (K (σ y)) z`. Lumpability
gives `Q (π x) y = fibreMass π (K x) y`. Summing a fibre mass over all fibres gives the total sum,
so the rows of `Q` and the pushed-forward law sum to `1`. By induction on the list,
`projectedTail π K x ys = chainTail Q (π x) ys`, because a factor depending only on `π x` comes
out of a fibre mass. The last claim follows in the same way.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_02761.main := by
  intro X Y _ _ _ π μ K hπ hμ hμ1 hK hK1 hlump
  have hswap : ∀ w : X → ℝ, ∑ y, OMA.S_arxiv_2008_02761.fibreMass π w y = ∑ x, w x := by
    intro w
    show ∑ y, ∑ x, (if π x = y then w x else 0) = ∑ x, w x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]
    exact if_pos (Finset.mem_univ _)
  have hmul : ∀ (w : X → ℝ) (c : Y → ℝ) (y : Y),
      OMA.S_arxiv_2008_02761.fibreMass π (fun x => w x * c (π x)) y
        = OMA.S_arxiv_2008_02761.fibreMass π w y * c y := by
    intro w c y
    show ∑ x, (if π x = y then w x * c (π x) else 0) = (∑ x, if π x = y then w x else 0) * c y
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : π x = y
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h, zero_mul]
  have hnn : ∀ w : X → ℝ, (∀ x, 0 ≤ w x) →
      ∀ y, 0 ≤ OMA.S_arxiv_2008_02761.fibreMass π w y := by
    intro w hw y
    show 0 ≤ ∑ x, (if π x = y then w x else 0)
    refine Finset.sum_nonneg fun x _ => ?_
    by_cases h : π x = y
    · rw [if_pos h]
      exact hw x
    · exact (if_neg h).ge
  obtain ⟨σ, hσ⟩ : ∃ σ : Y → X, ∀ y, π (σ y) = y :=
    ⟨Function.surjInv hπ, Function.surjInv_eq hπ⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : Y → Y → ℝ,
      ∀ y z, Q y z = OMA.S_arxiv_2008_02761.fibreMass π (K (σ y)) z :=
    ⟨fun y z => OMA.S_arxiv_2008_02761.fibreMass π (K (σ y)) z, fun _ _ => rfl⟩
  have hQ : ∀ x y, Q (π x) y = OMA.S_arxiv_2008_02761.fibreMass π (K x) y := fun x y =>
    (hQdef (π x) y).trans (hlump _ _ (hσ (π x)) y)
  have key : ∀ (ys : List Y) (x : X),
      OMA.S_arxiv_2008_02761.projectedTail π K x ys
        = OMA.S_arxiv_2008_02761.chainTail Q (π x) ys := by
    intro ys
    induction ys with
    | nil =>
      intro x
      rfl
    | cons y ys ih =>
      intro x
      show OMA.S_arxiv_2008_02761.fibreMass π
          (fun z => K x z * OMA.S_arxiv_2008_02761.projectedTail π K z ys) y
        = Q (π x) y * OMA.S_arxiv_2008_02761.chainTail Q y ys
      have e : (fun z => K x z * OMA.S_arxiv_2008_02761.projectedTail π K z ys)
          = fun z => K x z * OMA.S_arxiv_2008_02761.chainTail Q (π z) ys :=
        funext fun z => by rw [ih z]
      rw [e, hmul (K x) (fun y' => OMA.S_arxiv_2008_02761.chainTail Q y' ys) y, hQ x y]
  refine ⟨Q, fun y z => ?_, fun y => ?_, hQ, hnn μ hμ, (hswap μ).trans hμ1, fun y ys => ?_⟩
  · rw [hQdef]
    exact hnn (K (σ y)) (hK (σ y)) z
  · exact (Finset.sum_congr rfl fun z _ => hQdef y z).trans
      ((hswap (K (σ y))).trans (hK1 (σ y)))
  · have e : (fun x => μ x * OMA.S_arxiv_2008_02761.projectedTail π K x ys)
        = fun x => μ x * OMA.S_arxiv_2008_02761.chainTail Q (π x) ys :=
      funext fun x => by rw [key ys x]
    rw [e]
    exact hmul μ (fun y' => OMA.S_arxiv_2008_02761.chainTail Q y' ys) y
