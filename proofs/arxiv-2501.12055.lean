import OMAStatements.S_arxiv_2501_12055

open Polynomial OMA.S_arxiv_2501_12055

private theorem choices_sum (p : Walk) (a : Fin 3) (c : ℕ) (v : Vertex) :
    ((choices p a c v).map fun q => q.endpoint.weight).sum = (c : ℤ[X]) * v.weight := by
  simp [choices, List.map_map, Function.comp_def, List.sum_replicate, nsmul_eq_mul]

private theorem up_degree (k : ℕ) (p q : Walk) (h : q ∈ extensions k p) :
    q.endpoint.degree = p.endpoint.degree + 1 := by
  rcases p with ⟨⟨b, i, j⟩, e⟩
  cases b <;> cases j <;> simp [extensions, choices] at h <;>
    grind [Vertex.degree]

private theorem step_weight (k : ℕ) (hk : 0 < k) (p : Walk) :
    advance k (p.endpoint.degree + 1) p.endpoint.weight =
    ((extensions k p).map fun q => q.endpoint.weight).sum := by
  rcases p with ⟨⟨b, i, j⟩, e⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [extensions, List.map_append, List.sum_append, choices_sum]
  cases b <;> cases i <;> cases j <;>
    simp [advance, Vertex.degree, Vertex.weight,
      List.map_append, List.sum_append, derivative_mul, derivative_pow,
      derivative_add, C_eq_natCast] 
  all_goals try simp only [pow_succ]
  all_goals try push_cast
  all_goals ring

private theorem step_sum (k n : ℕ) (hk : 0 < k) (l : List Walk)
    (h : ∀ p ∈ l, p.endpoint.degree = n) :
    advance k (n+1) (l.map fun p => p.endpoint.weight).sum =
    ((l.flatMap (extensions k)).map fun p => p.endpoint.weight).sum := by
  induction l with
  | nil => simp [advance]
  | cons p l ih =>
    have hp := step_weight k hk p
    rw [h p (by simp)] at hp
    have hl := ih (fun q hq => h q (by simp [hq]))
    simpa [advance, derivative_add, mul_add, add_add_add_comm, List.map_append] using
      congrArg₂ (· + ·) hp hl

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12055.main := by
  intro k hk n
  induction n with
  | zero => simp [walks, eulerian, advance, Vertex.degree, Vertex.weight]
  | succ n ih =>
    constructor
    · intro q hq
      obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hq
      rw [up_degree k p q h, ih.1 p hp]
    · exact (congrArg (advance k (n+1)) ih.2).trans (step_sum k n hk _ ih.1)
