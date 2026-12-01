import OMAStatements.S_arxiv_2507_21505

open OMA.S_arxiv_2507_21505

namespace OMA.X_arxiv_2507_21505

private abbrev a : G := PresentedGroup.of 0
private abbrev b : G := PresentedGroup.of 1
private abbrev t : G := PresentedGroup.of 2

private lemma rel1 : b*a*b⁻¹ = a^2 := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels)
    (x := FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)
    (y := FreeGroup.of 0 ^ 2) (by simp [rels])
  simpa only [a,b,PresentedGroup.of,map_mul,map_inv,map_pow] using h

private lemma rel2 : t*a*t⁻¹ = b := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels)
    (x := FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹)
    (y := FreeGroup.of 1) (by simp [rels])
  simpa only [a,b,t,PresentedGroup.of,map_mul,map_inv] using h

private lemma conj_pow (g x : G) (n : ℕ) : g*x^n*g⁻¹ = (g*x*g⁻¹)^n := by
  simpa only [MulAut.conj_apply] using map_pow (MulAut.conj g) x n

private lemma doubling (n : ℕ) : b^n*a*(b^n)⁻¹ = a^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show b^(n+1) = b*b^n by rw [pow_succ'], mul_inv_rev]
    calc
      _ = b * (b^n*a*(b^n)⁻¹) * b⁻¹ := by group
      _ = a^(2^(n+1)) := by rw [ih, conj_pow, rel1, ← pow_mul, pow_succ']

private def flip (p : Fin 3 × Bool) : Fin 3 × Bool := (p.1, !p.2)

private lemma flip_letter (p : Fin 3 × Bool) : letter (flip p) = (letter p)⁻¹ := by
  rcases p with ⟨i, _ | _⟩ <;> simp [letter,flip]

private lemma inverse_word (l : List (Fin 3 × Bool)) :
    ((l.reverse.map flip).map letter).prod = (l.map letter).prod⁻¹ := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_inv_rev, flip_letter, mul_one, ih]

end OMA.X_arxiv_2507_21505

open OMA.X_arxiv_2507_21505

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_21505.main := by
  intro m
  induction m with
  | zero => exact ⟨[(0,true)], by norm_num, by simp [letter,tower]⟩
  | succ m ih =>
    obtain ⟨l,hl,he⟩ := ih
    let v : List (Fin 3 × Bool) := (2,true) :: l ++ [(2,false)]
    have hv : (v.map letter).prod = b ^ tower m := by
      simp [v, List.map_append, List.prod_append, he, letter, ← mul_assoc, conj_pow, rel2]
    refine ⟨v ++ [(0,true)] ++ v.reverse.map flip, ?_, ?_⟩
    · simp only [v, List.length_append, List.length_map, List.length_reverse,
        List.length_cons, List.length_nil, pow_succ]
      omega
    · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, inverse_word, hv]
      exact doubling (tower m)
