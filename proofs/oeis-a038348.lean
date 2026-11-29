import OMAStatements.S_oeis_a038348

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a038348

private lemma scalar_pos (j : Nat) : 0 < scalar j := by
  unfold scalar
  split_ifs with h
  · have hsum : 0 ≤ ∑' m : Nat, (((m : ℝ) + 2) ^ j)⁻¹ :=
      tsum_nonneg (fun m => by positivity)
    exact div_pos (by linarith) (pow_pos Real.pi_pos j)
  · norm_num

private lemma contribution_pos {n : Nat} (p : Nat.Partition n) : 0 < contribution p := by
  unfold contribution
  have hnum : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hprod : 0 < (p.parts.map (fun j => scalar j / (j : ℝ))).prod := by
    apply Multiset.prod_pos
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨j, hj, rfl⟩
    exact div_pos (scalar_pos j) (Nat.cast_pos.mpr (p.parts_pos hj))
  have hden : 0 < ∏ j ∈ p.parts.toFinset, ((p.parts.count j).factorial : ℝ) :=
    Finset.prod_pos (fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact div_pos (mul_pos hnum hprod) hden

private lemma coefficient_ne_zero {n : Nat} (p₀ : Nat.Partition n) :
    coefficient n (collect p₀.parts) ≠ 0 := by
  unfold coefficient
  apply mul_ne_zero (pow_ne_zero n (by norm_num))
  have hle : contribution p₀ ≤
      ∑ p : Nat.Partition n, if collect p.parts = collect p₀.parts then contribution p else 0 := by
    have h1 := Finset.single_le_sum
      (f := fun p : Nat.Partition n =>
        if collect p.parts = collect p₀.parts then contribution p else 0)
      (fun p _ => by split_ifs; exact le_of_lt (contribution_pos p); exact le_refl 0)
      (Finset.mem_univ p₀)
    simpa using h1
  linarith [contribution_pos p₀]

private lemma collect_sum (m : Multiset Nat) : (collect m).sum = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [collect]
  | cons a s ih =>
    have ha : (atoms a).sum = a := by
      unfold atoms
      split_ifs with h
      · simp
        omega
      · simp
    simpa [collect, Multiset.cons_bind, ha] using congrArg (a + ·) ih

private lemma collect_of_allowed {m : Multiset Nat} (hm : ∀ j ∈ m, allowed j) :
    collect m = m := by
  induction m using Multiset.induction_on with
  | empty => simp [collect]
  | cons a s ih =>
    have ha : atoms a = {a} := by
      rcases hm a (Multiset.mem_cons_self a s) with rfl | h
      · simp [atoms]
      · simp [atoms, show a % 2 ≠ 0 by omega]
    have hs : collect s = s := ih (fun j hj => hm j (Multiset.mem_cons_of_mem hj))
    simpa [collect, Multiset.cons_bind, ha] using congrArg (a ::ₘ ·) hs

private lemma terms_eq (n : Nat) :
    terms n = (Nat.Partition.restricted n allowed).image (fun p => p.parts) := by
  ext m
  simp only [terms, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨p, rfl⟩, _⟩
    have hmem : ∀ x ∈ collect p.parts, 0 < x ∧ allowed x := by
      intro x hx
      rcases Multiset.mem_bind.mp hx with ⟨j, hj, hxj⟩
      have hjpos : 0 < j := p.parts_pos hj
      unfold atoms at hxj
      split_ifs at hxj with h
      · rw [Multiset.mem_replicate] at hxj
        exact ⟨by omega, Or.inl hxj.2⟩
      · rw [Multiset.mem_singleton] at hxj
        exact ⟨by omega, Or.inr (by omega)⟩
    refine ⟨{ parts := collect p.parts
              parts_pos := fun hx => (hmem _ hx).1
              parts_sum := by rw [collect_sum, p.parts_sum] }, ?_, rfl⟩
    intro x hx
    exact (hmem x hx).2
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨q, collect_of_allowed hq⟩, ?_⟩
    rw [← collect_of_allowed hq]
    exact coefficient_ne_zero q

end OMA.S_oeis_a038348

theorem OMA.solution : type_of% @OMA.S_oeis_a038348.main := by
  intro n
  rw [OMA.S_oeis_a038348.terms_eq,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.Partition.ext h)]
  rfl
