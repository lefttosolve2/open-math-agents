import OMAStatements.S_mo_45135

open Polynomial Filter Set

private theorem fixedPoint (p : ℝ[X]) (hp : 2 ≤ p.natDegree)
    (hs : Function.Surjective p.eval) (hi : Function.Injective p.eval) :
    ∃ x : ℝ, p.eval x = x := by
  let q := p - X
  have hd : (X : ℝ[X]).degree < p.degree := by
    have hp0 : p ≠ 0 := by
      intro hz
      subst p
      simp at hp
    rw [degree_X, degree_eq_natDegree hp0]
    exact_mod_cast (by omega : 1 < p.natDegree)
  have hq : q.degree = p.degree := degree_sub_eq_left_of_degree_lt hd
  have hl : q.leadingCoeff = p.leadingCoeff := leadingCoeff_sub_of_degree_lt hd
  have hqn : q.natDegree = p.natDegree := natDegree_eq_of_degree_eq hq
  have hd' : 0 < p.degree := lt_trans (by simp) hd
  have hdq : 0 < q.degree := hq ▸ hd'
  have hb : (q.comp (-X)).leadingCoeff = (p.comp (-X)).leadingCoeff := by
    rw [comp_neg_X_leadingCoeff_eq, comp_neg_X_leadingCoeff_eq, hl, hqn]
  have hc : 0 < (q.comp (-X)).degree := by simpa using hdq
  have hdcomp : 0 < (p.comp (-X)).degree := by simpa using hd'
  have hsame (r s : ℝ[X]) (hr : 0 < r.degree) (hs : 0 < s.degree)
      (h : r.leadingCoeff = s.leadingCoeff) :
      (Tendsto r.eval atTop atTop → Tendsto s.eval atTop atTop) ∧
      (Tendsto r.eval atTop atBot → Tendsto s.eval atTop atBot) := by
    simp only [tendsto_atTop_iff_leadingCoeff_nonneg, tendsto_atBot_iff_leadingCoeff_nonpos,
      hr, hs, h, true_and, imp_self, and_self]
  have hneg : Function.Surjective (p.comp (-X)).eval := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨-x, by simp⟩
  have hright := hsame p q hd' hdq hl.symm
  have hleft := hsame (p.comp (-X)) (q.comp (-X)) hdcomp hc hb.symm
  have hmono := p.continuous.strictMono_of_inj hi
  have hcross (u v : ℝ) (hu : q.eval u ≤ 0) (hv : 0 ≤ q.eval v) : ∃ x, p.eval x = x := by
    have hz : (0 : ℝ) ∈ range q.eval := by
      apply (isPreconnected_range q.continuous).ordConnected.out (mem_range_self u) (mem_range_self v)
      exact ⟨hu, hv⟩
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, sub_eq_zero.mp (by simpa [q] using hx)⟩
  have getPos {r : ℝ[X]} (h : Tendsto r.eval atTop atTop) : ∃ x, 0 ≤ r.eval x :=
    (h.eventually_ge_atTop 0).exists
  have getNeg {r : ℝ[X]} (h : Tendsto r.eval atTop atBot) : ∃ x, r.eval x ≤ 0 :=
    (h.eventually_le_atBot 0).exists
  rcases hmono with hinc | hdec
  · have h₁ : Tendsto p.eval atTop atTop := hinc.monotone.tendsto_atTop_atTop (fun y => by
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, le_rfl⟩)
    have hpdec : Antitone (p.comp (-X)).eval :=
      fun x y h => by simpa using hinc.monotone (neg_le_neg h)
    have h₂ : Tendsto (p.comp (-X)).eval atTop atBot := tendsto_atTop_atBot_of_antitone hpdec (fun y => by
      obtain ⟨x, rfl⟩ := hneg y
      exact ⟨x, le_rfl⟩)
    obtain ⟨u, hu⟩ := getNeg (hleft.2 h₂)
    obtain ⟨v, hv⟩ := getPos (hright.1 h₁)
    exact hcross (-u) v (by simpa using hu) hv
  · have h₁ : Tendsto p.eval atTop atBot := tendsto_atTop_atBot_of_antitone hdec.antitone (fun y => by
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, le_rfl⟩)
    have hpinc : Monotone (p.comp (-X)).eval :=
      fun x y h => by simpa using hdec.antitone (neg_le_neg h)
    have h₂ : Tendsto (p.comp (-X)).eval atTop atTop := hpinc.tendsto_atTop_atTop (fun y => by
      obtain ⟨x, rfl⟩ := hneg y
      exact ⟨x, le_rfl⟩)
    obtain ⟨u, hu⟩ := getNeg (hright.2 h₁)
    obtain ⟨v, hv⟩ := getPos (hleft.1 h₂)
    exact hcross u (-v) hu (by simpa using hv)

theorem OMA.solution : type_of% @OMA.S_mo_45135.main := by
  rintro ⟨F, p, hp, h, hn⟩
  have hi : Function.Injective p.eval := by
    intro x y hxy
    change p.eval x = p.eval y at hxy
    rw [h x, h y] at hxy
    exact F.symm.injective (add_left_cancel (F.injective hxy))
  have hs : Function.Surjective p.eval := by
    intro y
    refine ⟨F (F.symm y - 1), ?_⟩
    change p.eval (F (F.symm y - 1)) = y
    rw [h, F.symm_apply_apply, show 1 + (F.symm y - 1) = F.symm y by ring, F.apply_symm_apply]
  obtain ⟨x, hx⟩ := fixedPoint p hp hs hi
  exact hn x hx
