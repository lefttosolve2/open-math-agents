import OMAStatements.S_arxiv_2209_04597

open OMA.S_arxiv_2209_04597 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main := by
  intro C d hne hpos hcop hd hdiv
  have pdvd : ∀ T ⊆ C, ∀ j : ℕ, (∀ c ∈ T, c ∣ j) → (∏ c ∈ T, c) ∣ j := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ j _; simp
    | insert a s ha ih =>
      intro hsub j hall
      rw [Finset.prod_insert ha]
      have hs : s ⊆ C := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hcp : Nat.Coprime a (∏ c ∈ s, c) := by
        refine Nat.Coprime.prod_right (fun x hx => ?_)
        exact hcop (hsub (Finset.mem_insert_self a s)) (hsub (Finset.mem_insert_of_mem hx))
          (fun h => ha (h ▸ hx))
      exact hcp.mul_dvd_of_dvd_of_dvd (hall a (Finset.mem_insert_self a s))
        (ih hs j (fun x hx => hall x (Finset.mem_insert_of_mem hx)))
  have hg : ∀ j, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) =
      ∑ T ∈ C.powerset, (if (∏ c ∈ T, c) ∣ j then (((∏ c ∈ T, c : ℕ)) : ℤ) else 0) *
        (-1) ^ (C \ T).card := by
    intro j
    have h1 : ∀ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) = (if c ∣ j then (c : ℤ) else 0) + (-1) := by
      intro c _
      split_ifs <;> ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    rw [Finset.prod_const]
    congr 1
    have hTC : T ⊆ C := Finset.mem_powerset.1 hT
    by_cases hall : ∀ c ∈ T, c ∣ j
    · have hdvd : (∏ c ∈ T, c) ∣ j :=
        pdvd T hTC j hall
      rw [if_pos hdvd, Finset.prod_congr rfl (fun c hc => if_pos (hall c hc))]
      push_cast
      rfl
    · push Not at hall
      obtain ⟨c, hc, hcj⟩ := hall
      have hn : ¬ (∏ c ∈ T, c) ∣ j := fun h => hcj (dvd_trans (Finset.dvd_prod_of_mem _ hc) h)
      rw [if_neg hn]
      exact Finset.prod_eq_zero hc (if_neg hcj)
  rw [Finset.sum_congr rfl (fun j _ => hg j), Finset.sum_comm]
  have hcount : ∀ m : ℕ, 0 < m → m ∣ d →
      ∑ j ∈ Finset.range d, (if m ∣ j then (m : ℤ) else 0) = d := by
    intro m hm hmd
    obtain ⟨q, rfl⟩ := hmd
    clear hd hdiv
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro x hx hx0
        rw [if_neg]
        intro h
        have := (Nat.dvd_add_right (dvd_mul_right m q)).1 h
        exact hx0 (Nat.eq_zero_of_dvd_of_lt this (Finset.mem_range.1 hx))
      · intro h
        simp at h
        omega
  have hT : ∀ T ∈ C.powerset, ∑ j ∈ Finset.range d,
      (if (∏ c ∈ T, c) ∣ j then (((∏ c ∈ T, c : ℕ)) : ℤ) else 0) * (-1) ^ (C \ T).card =
      (d : ℤ) * (-1) ^ (C \ T).card := by
    intro T hT'
    have hTC : T ⊆ C := Finset.mem_powerset.1 hT'
    rw [← Finset.sum_mul, hcount _ (Finset.prod_pos (fun c hc => hpos c (hTC hc)))
      (pdvd T hTC d (fun c hc => hdiv c (hTC hc)))]
  rw [Finset.sum_congr rfl hT, ← Finset.mul_sum]
  have h0 : ∑ T ∈ C.powerset, (-1 : ℤ) ^ (C \ T).card = 0 := by
    have := Finset.prod_add (fun _ => (1 : ℤ)) (fun _ => (-1 : ℤ)) C
    simp only [Finset.prod_const_one, one_mul, Finset.prod_const] at this
    rw [← this, add_neg_cancel, zero_pow (Finset.card_ne_zero.2 hne)]
  rw [h0, mul_zero]
