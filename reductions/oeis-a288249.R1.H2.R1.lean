import OMAReductions.R_oeis_a288249_R1

namespace OMA.R_oeis_a288249_R1_H2_R1
open OMA.S_oeis_a288249

/-- Replacing one edge costs the triangle determinant minus one in signed area
plus edge count. This identity also applies to open and self-crossing chains. -/
lemma score_after_cut {P : Type*} (w : P → P → ℤ) (pre post : List (P × P)) (p q r : P) :
    let score (es : List (P × P)) : ℤ := (es.map (fun e => w e.1 e.2)).sum + es.length
    score (pre ++ [(p,r),(r,q)] ++ post) =
      score (pre ++ [(p,q)] ++ post) - (w p q - w p r - w r q - 1) := by
  simp
  omega

/-- If each step is nonincreasing and a step with equal endpoints' scores is
sharp, a chain whose total score did not decrease consists of sharp steps. -/
lemma sharp_chain {α : Type*} {positive sharp : α → α → Prop} (score : α → ℤ)
    (step : ∀ {s t}, positive s t → score t ≤ score s ∧ (score s ≤ score t → sharp s t))
    {s t : α} (path : Relation.ReflTransGen positive s t) :
    score t ≤ score s ∧ (score s ≤ score t → Relation.ReflTransGen sharp s t) := by
  induction path with
  | refl => exact ⟨le_rfl, fun _ => .refl⟩
  | tail _ last ih =>
    obtain ⟨hd, he⟩ := step last
    exact ⟨hd.trans ih.1, fun h => (ih.2 (h.trans hd)).tail (he (ih.1.trans h))⟩

/-- For large sizes, give a positive-determinant cut construction of a valid polygon
whose final signed shoelace sum reaches the proposed lower bound. No individual
triangle in the construction is required to have minimum area. -/
def H1 : Prop :=
  let wedge (p q : ℤ × ℤ) := p.1 * q.2 - q.1 * p.2
  let positive (s t : List ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
    ∃ pre post p q r, s = pre ++ [(p,q)] ++ post ∧
      t = pre ++ [(p,r),(r,q)] ++ post ∧ 0 < wedge p q - wedge p r - wedge r q
  ∀ n : ℕ, 30 < n →
    let k : ℤ := n
    let a : ℤ × ℤ := (2, 3)
    let b : ℤ × ℤ := (4, 4)
    let c : ℤ × ℤ := (3, 2)
    let d : ℤ × ℤ := (k-1, 1)
    let e : ℤ × ℤ := (k, k-2)
    let f : ℤ × ℤ := (k-2, k)
    let g : ℤ × ℤ := (1, k-1)
    let seed := [(a,b), (b,c), (c,d), (d,e), (e,f), (f,g), (g,a)]
    ∃ x y : ℕ → ℕ, Valid n x y ∧
      let v (i : ℕ) : ℤ × ℤ := (x i, y i)
      let edges := (List.range n).map (fun i => (v i, v ((i+1)%n)))
      Relation.ReflTransGen positive seed edges ∧
        2*k^2 - 9*(k-1) ≤ (edges.map (fun e => wedge e.1 e.2)).sum

/-- The eight initial sizes admit valid, unit-cut seed fillings. -/
def H2 : Prop :=
  let wedge (p q : ℤ × ℤ) := p.1 * q.2 - q.1 * p.2
  let unit (s t : List ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
    ∃ pre post p q r, s = pre ++ [(p,q)] ++ post ∧
      t = pre ++ [(p,r),(r,q)] ++ post ∧ wedge p q - wedge p r - wedge r q = 1
  ∀ n : ℕ, 22 < n → n ≤ 30 →
    let k : ℤ := n
    let a : ℤ × ℤ := (2, 3)
    let b : ℤ × ℤ := (4, 4)
    let c : ℤ × ℤ := (3, 2)
    let d : ℤ × ℤ := (k-1, 1)
    let e : ℤ × ℤ := (k, k-2)
    let f : ℤ × ℤ := (k-2, k)
    let g : ℤ × ℤ := (1, k-1)
    let seed := [(a,b), (b,c), (c,d), (d,e), (e,f), (f,g), (g,a)]
    ∃ x y : ℕ → ℕ, Valid n x y ∧
      let v (i : ℕ) : ℤ × ℤ := (x i, y i)
      let edges := (List.range n).map (fun i => (v i, v ((i+1)%n)))
      Relation.ReflTransGen unit seed edges

theorem main : H1 → H2 → OMA.R_oeis_a288249_R1.H2 := by
  intro hlarge hbase n hn
  by_cases hsmall : n ≤ 30
  · exact hbase n hn hsmall
  obtain ⟨x, y, hv, hc, harea⟩ := hlarge n (by omega)
  let wedge (p q : ℤ × ℤ) := p.1 * q.2 - q.1 * p.2
  let positive (s t : List ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
    ∃ pre post p q r, s = pre ++ [(p,q)] ++ post ∧
      t = pre ++ [(p,r),(r,q)] ++ post ∧ 0 < wedge p q - wedge p r - wedge r q
  let unit (s t : List ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
    ∃ pre post p q r, s = pre ++ [(p,q)] ++ post ∧
      t = pre ++ [(p,r),(r,q)] ++ post ∧ wedge p q - wedge p r - wedge r q = 1
  let k : ℤ := n
  let a : ℤ × ℤ := (2, 3)
  let b : ℤ × ℤ := (4, 4)
  let c : ℤ × ℤ := (3, 2)
  let d : ℤ × ℤ := (k-1, 1)
  let e : ℤ × ℤ := (k, k-2)
  let f : ℤ × ℤ := (k-2, k)
  let g : ℤ × ℤ := (1, k-1)
  let seed := [(a,b), (b,c), (c,d), (d,e), (e,f), (f,g), (g,a)]
  let v (i : ℕ) : ℤ × ℤ := (x i, y i)
  let edges := (List.range n).map (fun i => (v i, v ((i+1)%n)))
  let score (es : List ((ℤ × ℤ) × (ℤ × ℤ))) : ℤ :=
    (es.map (fun e => wedge e.1 e.2)).sum + es.length
  have step {s t} (h : positive s t) : score t ≤ score s ∧ (score s ≤ score t → unit s t) := by
    obtain ⟨pre, post, p, q, r, rfl, rfl, hd⟩ := h
    have changeScore := score_after_cut wedge pre post p q r
    change score _ = score _ - (wedge p q - wedge p r - wedge r q - 1) at changeScore
    exact ⟨by omega, fun _ => ⟨pre, post, p, q, r, rfl, rfl, by omega⟩⟩
  have seedScore : score seed = 2*k^2 - 9*(k-1) + n := by
    simp [score, seed, a, b, c, d, e, f, g, k, wedge]
    ring
  change Relation.ReflTransGen positive seed edges at hc
  change 2*k^2 - 9*(k-1) ≤ (edges.map (fun e => wedge e.1 e.2)).sum at harea
  have reaches : score seed ≤ score edges := by
    rw [seedScore]
    simpa [score, edges] using add_le_add_left harea (n : ℤ)
  exact ⟨x, y, hv, (sharp_chain score step hc).2 reaches⟩

end OMA.R_oeis_a288249_R1_H2_R1
