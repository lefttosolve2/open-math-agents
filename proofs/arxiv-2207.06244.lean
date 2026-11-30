import OMAStatements.S_arxiv_2207_06244

open SimpleGraph SimpleGraph.Walk OMA.S_arxiv_2207_06244
open scoped Sym2

private lemma sign_sq (a : ℤˣ) : a * a = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp

private lemma sign_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    (s : Sym2 V → ℤˣ) (p : G.Walk u v) (q : G.Walk v w) :
    walkSign s (p.append q) = walkSign s p * walkSign s q := by
  simp [walkSign, edges_append]

private lemma sign_reverse {V : Type*} {G : SimpleGraph V} {u v : V}
    (s : Sym2 V → ℤˣ) (p : G.Walk u v) : walkSign s p.reverse = walkSign s p := by
  simp [walkSign, edges_reverse, List.map_reverse, List.prod_reverse]

private lemma sign_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (s : Sym2 V → ℤˣ) (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkSign s (p.copy hu hv) = walkSign s p := by
  simp [walkSign, edges_copy]

private lemma short_closed_positive {V : Type*} {G : SimpleGraph V}
    (s : Sym2 V → ℤˣ) {u : V} (p : G.Walk u u) (h : p.length < 3) :
    walkSign s p = 1 := by
  cases p with
  | nil => rfl
  | @cons u w _ e p =>
    cases p with
    | nil => exact (e.ne rfl).elim
    | cons f p =>
      cases p with
      | nil =>
        change s s(u, w) * (s s(w, u) * 1) = 1
        rw [mul_one, show s(w, u) = s(u, w) from Sym2.eq_swap, sign_sq]
      | cons g p => simp only [length_cons] at h; omega

private lemma closed_positive {V : Type*} {G : SimpleGraph V} (s : Sym2 V → ℤˣ)
    (h : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign s c = 1)
    (v : V) (p : G.Walk v v) : walkSign s p = 1 := by
  generalize hn : p.length = n
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hshort : p.length < 3
    · exact short_closed_positive s p hshort
    by_cases hp : p.tail.IsPath
    · exact h v p (isCycle_iff_isPath_tail_and_le_length.mpr ⟨hp, by omega⟩)
    have hi : ¬ Set.InjOn p.tail.getVert {i | i ≤ p.tail.length} :=
      fun h' => hp ((IsPath.getVert_injOn_iff _).mp h')
    rw [Set.InjOn] at hi
    push Not at hi
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hi
    have hsplit (i j : ℕ) (hij : i < j) (hj : j ≤ p.tail.length)
        (he : p.tail.getVert i = p.tail.getVert j) : walkSign s p = 1 := by
      let a := p.take (1 + i)
      let q := p.drop (1 + i)
      let b := q.take (j - i)
      let c := q.drop (j - i)
      have hbc : q.getVert (j - i) = p.getVert (1 + i) := by
        simpa only [q, tail, drop_getVert, show 1 + i + (j - i) = 1 + j by omega] using he.symm
      let middle := b.copy rfl hbc
      let rest := a.append (c.copy hbc rfl)
      have ht : p.tail.length = p.length - 1 := length_tail p
      have hj' : j ≤ p.length - 1 := ht ▸ hj
      have hm : middle.length < n := by
        simp only [middle, b, q, length_copy, take_length, drop_length]
        rw [Nat.min_eq_left (by omega)]
        omega
      have hr : rest.length < n := by
        simp only [rest, a, c, q, length_append, length_copy, take_length, drop_length]
        rw [Nat.min_eq_left (by omega)]
        omega
      have hm' := ih _ hm _ middle rfl
      have hr' := ih _ hr _ rest rfl
      change walkSign s (b.copy rfl hbc) = 1 at hm'
      change walkSign s (a.append (c.copy hbc rfl)) = 1 at hr'
      rw [sign_copy] at hm'
      rw [sign_append, sign_copy] at hr'
      calc
        walkSign s p = walkSign s a * (walkSign s b * walkSign s c) := by
          have habc := sign_append s (q.take (j - i)) (q.drop (j - i))
          rw [append_take_drop_eq] at habc
          have haq := sign_append s (p.take (1 + i)) (p.drop (1 + i))
          rw [append_take_drop_eq] at haq
          exact haq.trans (congrArg (walkSign s a * ·) habc)
        _ = 1 := by rw [hm', one_mul, hr']
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsplit a b hlt hb hab
    · exact hsplit b a hgt ha hab.symm

private lemma sign_from_labels {V : Type*} {G : SimpleGraph V}
    (s : Sym2 V → ℤˣ) (label : V → ℤˣ)
    (hs : ∀ u v, G.Adj u v → s s(u, v) = label u * label v)
    {u v : V} (p : G.Walk u v) : walkSign s p = label u * label v := by
  induction p with
  | nil => exact (sign_sq _).symm
  | @cons u w v e p ih =>
    change s s(u, w) * walkSign s p = label u * label v
    rw [hs _ _ e, ih, mul_assoc, ← mul_assoc (label w), sign_sq, one_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_06244.main := by
  classical
  intro V G s
  constructor
  · intro h
    let base (c : G.ConnectedComponent) := c.nonempty_supp.some
    have hb (v : V) : G.Reachable (base (G.connectedComponentMk v)) v :=
      SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).nonempty_supp.some_mem
    let p (v : V) := Classical.choice (hb v)
    refine ⟨fun v => walkSign s (p v), fun u v e => ?_⟩
    have he := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e
    let q := (p u).copy (congrArg base he) rfl
    have H := closed_positive s h _ ((q.concat e).append (p v).reverse)
    have hedge : walkSign s e.toWalk = s s(u, v) := by simp [walkSign]
    have H' : (walkSign s (p u) * s s(u, v)) * walkSign s (p v) = 1 := by
      simpa only [concat_eq_append, sign_append, sign_reverse, q, sign_copy, hedge] using H
    calc
      s s(u, v) = (walkSign s (p u) * walkSign s (p v)) *
          ((walkSign s (p u) * s s(u, v)) * walkSign s (p v)) := by
        calc
          _ = (walkSign s (p u) * walkSign s (p u)) *
                (walkSign s (p v) * walkSign s (p v)) * s s(u, v) := by
            simp only [sign_sq, one_mul]
          _ = _ := by ac_rfl
      _ = walkSign s (p u) * walkSign s (p v) := by rw [H', mul_one]
  · rintro ⟨label, hs⟩ v p _
    rw [sign_from_labels s label hs p, sign_sq]
