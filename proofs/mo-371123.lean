import OMAStatements.S_mo_371123

namespace AdaptiveQueries

open OMA.S_mo_371123 Set

def initial : Input := ⟨id, continuous_id, strictMono_id⟩

def Query.point : Query → I
  | .forward x => x
  | .inverse y => y

lemma response_of_fixed (g : Input) (q : Query) (hq : g.eval (Query.point q) = Query.point q) :
    response g q = some (Query.point q) := by
  cases q with
  | forward x => exact congrArg some hq
  | inverse y =>
    change g.eval y = y at hq
    have hy : ∃ x, g.eval x = y := ⟨y, hq⟩
    rw [response, dif_pos hy]
    congr
    exact g.increasing.injective ((Classical.choose_spec hy).trans hq.symm)

lemma finite_transcript (A : Strategy) (n : ℕ) (tr : Transcript) :
    ∃ S : Finset I, ∀ g : Input, (∀ x ∈ S, g.eval x = x) →
      run A g n tr = run A initial n tr := by
  classical
  induction n generalizing tr with
  | zero =>
    exact ⟨∅, fun g _ => by simp [run]⟩
  | succ n ih =>
    cases hA : A tr with
    | inr out =>
      exact ⟨∅, fun g _ => by simp [run, hA]⟩
    | inl q =>
      obtain ⟨S, hS⟩ := ih ((q, some (Query.point q)) :: tr)
      refine ⟨insert (Query.point q) S, fun g hg => ?_⟩
      have hq := response_of_fixed g q (hg _ (Finset.mem_insert_self _ _))
      have hq0 := response_of_fixed initial q rfl
      simpa only [run, hA, hq, hq0] using
        hS g (fun x hx => hg x (Finset.mem_insert_of_mem hx))

noncomputable def tent (l u x : ℝ) : ℝ := max x (min ((3 * x - l) / 2) ((x + u) / 2))

lemma continuous_tent (l u : ℝ) : Continuous (tent l u) := by
  unfold tent
  fun_prop

lemma strictMono_tent (l u : ℝ) : StrictMono (tent l u) := by
  have h₁ : StrictMono (fun x : ℝ => (3 * x - l) / 2) := by
    intro x y h
    dsimp
    linarith
  have h₂ : StrictMono (fun x : ℝ => (x + u) / 2) := by
    intro x y h
    dsimp
    linarith
  intro x y h
  unfold tent
  refine max_lt ?_ ?_
  · exact h.trans_le (le_max_left _ _)
  · have hm : min ((3 * x - l) / 2) ((x + u) / 2) <
        min ((3 * y - l) / 2) ((y + u) / 2) :=
      lt_min ((min_le_left _ _).trans_lt (h₁ h)) ((min_le_right _ _).trans_lt (h₂ h))
    exact hm.trans_le (le_max_right _ _)

lemma tent_eq_of_outside {l u x : ℝ} (hx : x ∉ Ioo l u) : tent l u x = x := by
  apply max_eq_left
  by_cases h : x ≤ l
  · exact (min_le_left _ _).trans (by linarith)
  · have hu : u ≤ x := le_of_not_gt fun h' => hx ⟨lt_of_not_ge h, h'⟩
    exact (min_le_right _ _).trans (by linarith)

lemma tent_gt {l u x : ℝ} (hx : x ∈ Ioo l u) : x < tent l u x :=
  (lt_min (by linarith [hx.1]) (by linarith [hx.2])).trans_le (le_max_right _ _)

noncomputable def perturbed (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) : Input where
  eval := fun x => ⟨tent l u x, by
    have h0 : tent l u 0 = 0 := tent_eq_of_outside fun h => (not_lt_of_ge hl) h.1
    have h1 : tent l u 1 = 1 := tent_eq_of_outside fun h => (not_lt_of_ge hu) h.2
    exact ⟨h0 ▸ (strictMono_tent l u).monotone x.property.1,
      h1 ▸ (strictMono_tent l u).monotone x.property.2⟩⟩
  continuous_eval := ((continuous_tent l u).comp continuous_subtype_val).subtype_mk _
  increasing := fun _ _ h => strictMono_tent l u h

lemma can_change (S : Finset I) :
    ∃ g : Input, (∀ x ∈ S, g.eval x = x) ∧ ∃ x, IsWitness g (1/2) (1/2) x := by
  let F : Set ℝ := Subtype.val '' (S : Set I)
  have hF : F.Finite := S.finite_toSet.image _
  have hne : (Ioo (0 : ℝ) (1/2) \ F).Nonempty := by
    by_contra hn
    have hsub : Ioo (0 : ℝ) (1/2) ⊆ F := by
      intro x hx
      by_contra hxF
      exact hn ⟨x, hx, hxF⟩
    exact (Ioo_infinite (by norm_num : (0 : ℝ) < 1/2)) (hF.subset hsub)
  obtain ⟨l, u, hlu, hsub⟩ :=
    (isOpen_Ioo.sdiff hF.isClosed).exists_Ioo_subset hne
  have hbounds : Ioo l u ⊆ Ioo (0 : ℝ) (1/2) := fun _ hx => (hsub hx).1
  obtain ⟨hl, hu⟩ := Ioo_subset_Ioo_iff hlu |>.mp hbounds
  let g := perturbed l u hl (by linarith)
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    exact tent_eq_of_outside fun hy => (hsub hy).2 ⟨x, hx, rfl⟩
  · obtain ⟨x, hxl, hxu⟩ := exists_between hlu
    have hx' := hbounds ⟨hxl, hxu⟩
    refine ⟨⟨x, ⟨hx'.1.le, by linarith [hx'.2]⟩⟩,
      ⟨by linarith [hx'.1], by linarith [hx'.2]⟩, ?_⟩
    change tent l u (x + 1/2) - tent l u x < 1/2
    rw [tent_eq_of_outside (fun h => (not_lt_of_ge (by linarith [hx'.1, hu])) h.2)]
    linarith [tent_gt (show x ∈ Ioo l u from ⟨hxl, hxu⟩)]

lemma initial_has_no_witness (x : I) : ¬ IsWitness initial (1/2) (1/2) x := by
  rintro ⟨_, h⟩
  change (x : ℝ) + 1/2 - (x : ℝ) < 1/2 at h
  linarith

lemma output_unique (A : Strategy) (g : Input) (tr : Transcript) (n m : ℕ)
    (out₁ out₂ : Option I) (hn : run A g n tr = some out₁)
    (hm : run A g m tr = some out₂) : out₁ = out₂ := by
  induction n generalizing m tr with
  | zero => cases m <;> cases heq : A tr <;> simp_all [run]
  | succ n ih =>
    cases m with
    | zero => cases heq : A tr <;> simp_all [run]
    | succ m =>
      cases heq : A tr with
      | inr out => simp_all [run]
      | inl q =>
        apply ih (m := m) (tr := (q, response g q) :: tr)
        · simpa [run, heq] using hn
        · simpa [run, heq] using hm

end AdaptiveQueries

open AdaptiveQueries OMA.S_mo_371123 Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371123.main) := by
  intro h
  have hp : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨A, hA⟩ := h (1/2) hp (1/2) hp
  obtain ⟨n, out, hrun, hcorrect⟩ := hA initial
  have hout : out = none := by
    cases out with
    | none => rfl
    | some x => exact (initial_has_no_witness x hcorrect).elim
  subst out
  obtain ⟨S, hS⟩ := finite_transcript A n []
  obtain ⟨g, hg, x, hx⟩ := can_change S
  have hrun' := (hS g hg).trans hrun
  obtain ⟨m, out, hm, hc⟩ := hA g
  have hsame : out = none := output_unique A g [] m n out none hm hrun' 
  subst out
  exact hc x hx
