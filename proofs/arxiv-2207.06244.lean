import OMAStatements.S_arxiv_2207_06244

open SimpleGraph OMA.S_arxiv_2207_06244
open scoped Sym2

namespace OMA.X_arxiv_2207_06244

variable {V : Type*} {G : SimpleGraph V} {u v w : V}
variable (sign : Sym2 V → ℤˣ)

private theorem self_mul (a : ℤˣ) : a*a = 1 := by
  apply Units.ext
  exact Int.isUnit_mul_self a.isUnit

private theorem sign_append (p : G.Walk u v) (q : G.Walk v w) :
    walkSign sign (p.append q) = walkSign sign p * walkSign sign q := by
  simp [walkSign, Walk.edges_append]

private theorem sign_reverse (p : G.Walk u v) :
    walkSign sign p.reverse = walkSign sign p := by
  simp [walkSign, Walk.edges_reverse, List.map_reverse]

private theorem sign_cons (h : G.Adj u v) (p : G.Walk v w) :
    walkSign sign (p.cons h) = sign s(u,v) * walkSign sign p := rfl

private theorem split_loop [DecidableEq V] (p : G.Walk u v) (hp : ¬ p.IsPath) :
    ∃ x, ∃ a : G.Walk u x, ∃ b : G.Walk x x, ∃ c : G.Walk x v,
      0 < b.length ∧ p = a.append (b.append c) := by
  induction p with
  | nil => exact (hp (by simp)).elim
  | @cons u w v h p ih =>
    by_cases hpath : p.IsPath
    · have hm : u ∈ p.support := by
        by_contra hn
        exact hp ((Walk.cons_isPath_iff h p).mpr ⟨hpath,hn⟩)
      refine ⟨u, .nil, (p.takeUntil u hm).cons h, p.dropUntil u hm, by simp, ?_⟩
      simp
    · obtain ⟨x,a,b,c,hb,he⟩ := ih hpath
      exact ⟨x,a.cons h,b,c,hb,congrArg (Walk.cons h) he⟩

private theorem closed_sign [DecidableEq V]
    (h : ∀ v (c : G.Walk v v), c.IsCycle → walkSign sign c = 1) :
    ∀ n v (p : G.Walk v v), p.length = n → walkSign sign p = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v p hn
    cases p with
    | nil => rfl
    | @cons v w _ e q =>
      by_cases hq : q.IsPath
      · by_cases hl : 3 ≤ q.length + 1
        · apply h v
          exact Walk.isCycle_iff_isPath_tail_and_le_length.mpr (by simpa using And.intro hq hl)
        · cases q with
          | nil => exact (e.ne rfl).elim
          | @cons w a _ e' q =>
            have h0 : q.length = 0 := by simp only [Walk.length_cons] at hl; omega
            have hnil := Walk.length_eq_zero_iff.mp h0
            have heq : a = v := hnil.eq
            subst a
            rw [hnil.eq_nil, sign_cons, sign_cons]
            change sign s(v,w) * (sign s(w,v) * 1) = 1
            rw [mul_one, ← Sym2.eq_swap, self_mul]
      · obtain ⟨x,a,b,c,hb,he⟩ := split_loop q hq
        have hl : n = a.length + b.length + c.length + 1 := by
          rw [Walk.length_cons, he, Walk.length_append, Walk.length_append] at hn
          omega
        have ha := ih b.length (by omega) x b rfl
        have hc := ih ((a.append c).cons e).length (by simp; omega) v ((a.append c).cons e) rfl
        rw [sign_cons, he, sign_append, sign_append, ha, one_mul]
        simpa only [sign_cons, sign_append] using hc

end OMA.X_arxiv_2207_06244

open OMA.X_arxiv_2207_06244

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_06244.main := by
  classical
  intro V G sign
  constructor
  · intro hb
    have hclosed {v : V} (p : G.Walk v v) : walkSign sign p = 1 :=
      closed_sign sign hb p.length v p rfl
    have hsame {u v : V} (p q : G.Walk u v) : walkSign sign p = walkSign sign q := by
      have hp := hclosed (p.append q.reverse)
      rw [sign_append, sign_reverse] at hp
      apply mul_right_cancel (b := walkSign sign q)
      rw [hp,self_mul]
    have hs (c : G.ConnectedComponent) : ∃ w, G.connectedComponentMk w = c := by
      induction c using ConnectedComponent.ind with
      | h w => exact ⟨w,rfl⟩
    let root (c : G.ConnectedComponent) := (hs c).choose
    have hr (c : G.ConnectedComponent) : G.connectedComponentMk (root c) = c :=
      (hs c).choose_spec
    let p (v : V) : G.Walk (root (G.connectedComponentMk v)) v :=
      Classical.choice (ConnectedComponent.exact (hr _))
    refine ⟨fun v => walkSign sign (p v), fun u v e => ?_⟩
    have hrt : root (G.connectedComponentMk u) = root (G.connectedComponentMk v) :=
      congrArg root (ConnectedComponent.sound e.reachable)
    let pu := (p u).copy hrt rfl
    have he := hsame (pu.append e.toWalk) (p v)
    rw [sign_append] at he
    have he' : walkSign sign (p u) * sign s(u,v) = walkSign sign (p v) := by
      simpa [pu, walkSign, Walk.edges_copy] using he
    calc
      sign s(u,v) = walkSign sign (p u) * (walkSign sign (p u) * sign s(u,v)) := by
        rw [← mul_assoc, self_mul, one_mul]
      _ = _ := by rw [he']
  · rintro ⟨label,hl⟩
    have hsign {u v : V} (p : G.Walk u v) : walkSign sign p = label u * label v := by
      induction p with
      | nil => simpa [walkSign] using (self_mul (label _)).symm
      | @cons u w v e p ih =>
        rw [sign_cons, hl u w e, ih, mul_assoc, ← mul_assoc (label w), self_mul, one_mul]
    intro v c _
    rw [hsign,self_mul]
