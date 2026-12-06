import OMAStatements.S_arxiv_1904_11237

namespace OMA.S_arxiv_1904_11237

open FreeGroup

abbrev Letter := Bool × Bool
abbrev Word := List Letter

private def flip (a : Letter) : Letter := (a.1, !a.2)

private def weight (a b : Letter) : ℤ :=
  if a.2 = b.2 then (if a.1 = b.1 then 0 else if a.1 then -1 else 1) else 0

private def score : Word → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: w => weight a b + score (b :: w)

private def boundary (u v : Word) : ℤ :=
  match u.getLast?, v.head? with
  | some a, some b => weight a b
  | _, _ => 0

private theorem weight_bound (a b : Letter) : -1 ≤ weight a b ∧ weight a b ≤ 1 := by
  simp only [weight]
  split_ifs <;> norm_num

private theorem weight_swap (a b : Letter) : weight b a = -weight a b := by
  rcases a with ⟨a, s⟩
  rcases b with ⟨b, t⟩
  cases a <;> cases b <;> cases s <;> cases t <;> decide

private theorem weight_flip (a b : Letter) : weight (flip a) (flip b) = weight a b := by
  rcases a with ⟨a, s⟩
  rcases b with ⟨b, t⟩
  cases a <;> cases b <;> cases s <;> cases t <;> decide

private theorem score_append (u v : Word) :
    score (u ++ v) = score u + score v + boundary u v := by
  induction u with
  | nil => simp [score, boundary]
  | cons a u ih =>
    cases u with
    | nil => cases v <;> simp [score, boundary, add_comm]
    | cons b u =>
      simp only [List.cons_append, score] at ih ⊢
      rw [ih]
      unfold boundary
      simp only [List.getLast?_cons_cons]
      ring

private theorem score_flip (u : Word) : score (u.map flip) = score u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u => simpa only [List.map_cons, score, weight_flip] using congrArg (weight a b + ·) ih

private theorem score_rev (u : Word) : score u.reverse = - score u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.reverse_cons, score_append, ih]
    cases u with
    | nil => simp [score, boundary]
    | cons b u =>
      simp [score, boundary, List.getLast?_reverse, weight_swap a b]

private theorem score_invRev (u : Word) : score (invRev u) = - score u := by
  change score (List.reverse (u.map flip)) = -score u
  rw [score_rev, score_flip]

private theorem boundary_bound (u v : Word) : -1 ≤ boundary u v ∧ boundary u v ≤ 1 := by
  unfold boundary
  split <;> first | exact weight_bound _ _ | norm_num

/-- Reduced multiplication removes only a common inverse word across the join. -/
private theorem cancel (u v : Word) (hu : IsReduced u) (hv : IsReduced v) :
    ∃ a b c : Word, u = a ++ c ∧ v = invRev c ++ b ∧ reduce (u ++ v) = a ++ b := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact ⟨[], v, [], rfl, rfl, by simpa using hv.reduce_eq⟩
  | append_singleton u x ih =>
    cases v with
    | nil => exact ⟨u ++ [x], [], [], by simp, rfl, by simpa using hu.reduce_eq⟩
    | cons y v =>
      by_cases h : x.1 = y.1 → x.2 = y.2
      · refine ⟨u ++ [x], y :: v, [], by simp, rfl, IsReduced.reduce_eq ?_⟩
        apply List.IsChain.append hu hv
        simpa using h
      · have hr : x.1 = y.1 ∧ x.2 ≠ y.2 := by simpa using h
        have he : y = flip x := by
          refine Prod.ext (show y.1 = (flip x).1 from hr.1.symm) ?_
          change y.2 = !x.2
          exact Bool.eq_not.mpr hr.2.symm
        subst y
        obtain ⟨a,b,c,ea,eb,ec⟩ := ih v (List.IsChain.left_of_append hu)
          (List.IsChain.tail hv)
        refine ⟨a,b,c ++ [x], ?_, ?_, ?_⟩
        · rw [ea, List.append_assoc]
        · rw [eb, invRev_append]
          rfl
        · rw [List.append_assoc, List.singleton_append]
          apply Eq.trans ?_ ec
          apply reduce.eq_of_red
          rcases x with ⟨l,s⟩
          exact Red.Step.to_red (Red.Step.not (L₁ := u))

private def q (g : FreeGroup Bool) : ℤ := score g.toWord

private theorem defect (g h : FreeGroup Bool) :
    -3 ≤ q (g * h) - q g - q h ∧ q (g * h) - q g - q h ≤ 3 := by
  obtain ⟨a,b,c,eg,eh,em⟩ := cancel g.toWord h.toWord isReduced_toWord isReduced_toWord
  unfold q
  rw [toWord_mul, em, eg, eh, score_append a b, score_append a c,
    score_append (invRev c) b, score_invRev]
  have := boundary_bound a b
  have := boundary_bound a c
  have := boundary_bound (invRev c) b
  omega

private theorem q_palindrome (g : FreeGroup Bool) (h : IsPalindrome g) : q g = 0 := by
  have hr := score_rev g.toWord
  rw [h] at hr
  unfold q
  omega

private theorem q_prod_le (xs : List Lattice) (h : ∀ g ∈ xs, IsBasedGeodesic g) :
    q xs.prod.1 ≤ 3 * (xs.length : ℤ) := by
  induction xs with
  | nil => simp [q, score]
  | cons g xs ih =>
    have hg := q_palindrome g.1 (h g List.mem_cons_self).1
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hd := (defect g.1 xs.prod.1).2
    simp only [List.prod_cons, Prod.fst_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private def witnessWord : Word := [(false,true), (true,true), (false,false), (true,false)]

private theorem witness_reduced : IsCyclicallyReduced witnessWord := by
  simp [witnessWord, IsCyclicallyReduced, isReduced_cons_cons]

private theorem score_repetitions (n : ℕ) :
    score (List.replicate n witnessWord).flatten = 2 * (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, score_append, ih, Nat.cast_succ]
    have b : boundary witnessWord (List.replicate n witnessWord).flatten = 0 := by
      cases n <;> simp [boundary, List.replicate_succ, witnessWord, weight]
    rw [b]
    change 2 + 2 * (n : ℤ) + 0 = 2 * ((n : ℤ) + 1)
    ring

private theorem q_witness (n : ℕ) : q (mk witnessWord ^ n) = 2 * (n : ℤ) := by
  rw [q, toWord_pow, toWord_mk, witness_reduced.isReduced.reduce_eq,
    (witness_reduced.flatten_replicate n).isReduced.reduce_eq, score_repetitions]

private theorem unbounded : ¬ HasFiniteDiameter := by
  rintro ⟨R,h⟩
  obtain ⟨xs,hprod,hgeo,hsize⟩ := h (mk witnessWord ^ (2 * R + 1), 1)
  have hb := q_prod_le xs hgeo
  rw [hprod] at hb
  change q (mk witnessWord ^ (2 * R + 1)) ≤ 3 * (xs.length : ℤ) at hb
  rw [q_witness] at hb
  push_cast at hb
  omega

end OMA.S_arxiv_1904_11237

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_11237.main) :=
  OMA.S_arxiv_1904_11237.unbounded
