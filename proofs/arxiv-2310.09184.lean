import OMAStatements.S_arxiv_2310_09184

open OMA.S_arxiv_2310_09184

private theorem weights_nonempty (p : ℝ) (T : Tree) : weights p T ≠ [] := by
  induction T with
  | leaf => simp [weights]
  | fork l r hl hr => simp [weights, hl]

private theorem weights_pos {p : ℝ} (hp : 0 < p) (hq : 0 < 1 - p) (T : Tree) :
    ∀ x ∈ weights p T, 0 < x := by
  induction T with
  | leaf => simp [weights]
  | fork l r hl hr =>
    intro x hx
    simp only [weights, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact mul_pos hp (hl a ha)
    · exact mul_pos hq (hr a ha)

private theorem sum_scale (c : ℝ) (xs : List ℝ) :
    (xs.map (c * ·)).sum = c * xs.sum := by
  simpa using List.sum_map_mul_left (l := xs) (f := id) (r := c)

private theorem sum_weights (p : ℝ) (T : Tree) : (weights p T).sum = 1 := by
  induction T with
  | leaf => simp [weights]
  | fork l r hl hr => simp [weights, List.sum_append, sum_scale, hl, hr]


theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09184.main := by
  intro p hp h₁ T U
  have hq : 0 < 1 - p := sub_pos.mpr h₁
  refine ⟨?_, fun h => h ▸ rfl⟩
  induction T generalizing U with
  | leaf =>
    cases U with
    | leaf => intro; rfl
    | fork L R =>
      intro h
      have hl := List.length_pos_iff.mpr (weights_nonempty p L)
      have hr := List.length_pos_iff.mpr (weights_nonempty p R)
      have hlen := congrArg List.length h
      simp only [weights, List.length_cons, List.length_nil, List.length_append,
        List.length_map] at hlen
      omega
  | fork l r ihl ihr =>
    cases U with
    | leaf =>
      intro h
      have hl := List.length_pos_iff.mpr (weights_nonempty p l)
      have hr := List.length_pos_iff.mpr (weights_nonempty p r)
      have hlen := congrArg List.length h
      simp only [weights, List.length_cons, List.length_nil, List.length_append,
        List.length_map] at hlen
      omega
    | fork L R =>
      intro h
      simp only [weights] at h
      have hsplit {a b : Tree} {extra : List ℝ}
          (he : (weights p b).map (p * ·) = (weights p a).map (p * ·) ++ extra) :
          extra = [] := by
        have hs := congrArg List.sum he
        simp only [List.sum_append, sum_scale, sum_weights, mul_one] at hs
        by_contra hn
        have hepos : ∀ x ∈ extra, 0 < x := by
          intro x hx
          have hx' : x ∈ (weights p b).map (p * ·) := by
            rw [he]
            exact List.mem_append_right _ hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
          exact mul_pos hp (weights_pos hp hq b y hy)
        have := List.sum_pos extra hepos hn
        linarith
      have hleft : (weights p l).map (p * ·) = (weights p L).map (p * ·) := by
        rcases List.append_eq_append_iff.mp h with ⟨extra, he, _⟩ | ⟨extra, he, _⟩
        · simpa [hsplit he] using he.symm
        · simpa [hsplit he] using he
      rw [hleft] at h
      have hright := (List.append_right_inj _).mp h
      have inj {c : ℝ} (hc : 0 < c) : Function.Injective (c * ·) :=
        fun _ _ e => mul_left_cancel₀ hc.ne' e
      rw [ihl L ((List.map_inj_right (fun _ _ e => inj hp e)).mp hleft),
        ihr R ((List.map_inj_right (fun _ _ e => inj hq e)).mp hright)]
