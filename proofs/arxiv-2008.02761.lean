import OMAStatements.S_arxiv_2008_02761

open OMA.S_arxiv_2008_02761 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_02761.main := by
  classical
  intro X Y _ _ _ π μ K hπ hμ hμsum hK hKsum h
  choose σ hσ using hπ
  let Q (y z : Y) := fibreMass π (K (σ y)) z
  have hQ (x : X) (y : Y) : Q (π x) y = fibreMass π (K x) y := h _ _ (hσ _) _
  have nonneg (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (y : Y) : 0 ≤ fibreMass π w y := by
    unfold fibreMass
    exact sum_nonneg fun i _ => by split <;> simp_all
  have mass (w : X → ℝ) : ∑ y, fibreMass π w y = ∑ x, w x := by
    unfold fibreMass
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp [eq_comm]
  have pull (w : X → ℝ) (g : Y → ℝ) (y : Y) :
      fibreMass π (fun x => w x * g (π x)) y = fibreMass π w y * g y := by
    unfold fibreMass
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases e : π x = y <;> simp [e]
  have tail (ys : List Y) (x : X) : projectedTail π K x ys = chainTail Q (π x) ys := by
    induction ys generalizing x with
    | nil => rfl
    | cons y ys ih =>
      simp only [projectedTail,chainTail,ih,hQ]
      exact pull (K x) (fun j => chainTail Q j ys) y
  refine ⟨Q,fun y z => nonneg _ (hK _) _,fun y => (mass _).trans (hKsum _),
    hQ,nonneg _ hμ,(mass _).trans hμsum,?_⟩
  intro y ys
  simpa only [tail] using pull μ (fun z => chainTail Q z ys) y
