import OMAStatements.S_oeis_a393997

-- Reduction oeis-a393997.R1 of A393997: Number of steps to reach the end of the cycle starting with n/(2n+1), or -1 if the end of the cycle is never reached, in the follo
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a393997_R1

open Function

/-- Starts whose odd denominator is already prime to three return to a bounded interval. -/
def H1 : Prop :=
  let step (d a : ℕ) := if Even a then a / 2 else 3 * a + d
  ∀ n : ℕ, ¬ 3 ∣ 2 * n + 1 → ∃ B : ℕ,
    ∀ t : ℕ, ∃ j : ℕ, t ≤ j ∧ (step (2 * n + 1))^[j] n ≤ B

/-- After removing the full power of three, the resulting integer orbits return
to bounded intervals. The reachability premise restricts the new starts to
states obtained from the original numerator by scaling. -/
def H2 : Prop :=
  let step (d a : ℕ) := if Even a then a / 2 else 3 * a + d
  ∀ n k d a : ℕ, 0 < k → 2 * n + 1 = 3 ^ k * d → ¬ 3 ∣ d →
    (∃ j : ℕ, (step (2 * n + 1))^[j] n = 3 ^ k * a) →
    ∃ B : ℕ, ∀ t : ℕ, ∃ j : ℕ, t ≤ j ∧ (step d)^[j] a ≤ B

section

variable (step : ℕ → ℕ → ℕ)

private theorem lattice_semiconj
    (hstep : ∀ d a, step d a = if Even a then a / 2 else 3 * a + d)
    {d : ℕ} (hd : Odd d) :
    Semiconj (fun a : ℕ => (a : ℚ) / (d : ℚ)) (step d) OMA.S_oeis_a393997.T := by
  intro a
  have hd0 : d ≠ 0 := by
    obtain ⟨b, hb⟩ := hd
    omega
  have hd0Q : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  let q : ℚ := (a : ℚ) / (d : ℚ)
  obtain ⟨c, hnum, hden⟩ := Rat.num_den_mk (by exact_mod_cast hd0)
    (Rat.natCast_div_eq_divInt a d : q = _)
  have hdZ : ¬ Even (d : ℤ) := by
    exact_mod_cast (Nat.not_even_iff_odd.mpr hd)
  have hc : ¬ Even c := fun hc => hdZ (hden ▸ Int.even_mul.mpr (Or.inl hc))
  have hpar : Even q.num ↔ Even a := by
    have hcast : Even (a : ℤ) ↔ Even a := by norm_cast
    rw [← hcast, hnum, Int.even_mul, or_iff_right hc]
  have heq : (a : ℚ) / (d : ℚ) = q := rfl
  change (step d a : ℚ) / (d : ℚ) = OMA.S_oeis_a393997.T q
  rw [hstep, OMA.S_oeis_a393997.T]
  by_cases ha : Even a
  · simp only [if_pos ha, if_pos (hpar.mpr ha)]
    obtain ⟨b, hb⟩ := ha
    have hb' : a / 2 = b := by omega
    rw [hb', ← heq, hb]
    push_cast
    ring
  · have hq : ¬ Even q.num := fun h => ha (hpar.mp h)
    simp only [if_neg ha, if_neg hq]
    rw [← heq]
    push_cast
    field_simp <;> ring

private theorem scale_semiconj
    (hstep : ∀ d a, step d a = if Even a then a / 2 else 3 * a + d)
    {c : ℕ} (hc : Odd c) (d : ℕ) :
    Semiconj (fun a : ℕ => c * a) (step d) (step (c * d)) := by
  intro a
  change c * step d a = step (c * d) (c * a)
  have hpar : Even (c * a) ↔ Even a := by
    rw [Nat.even_mul, or_iff_right (Nat.not_even_iff_odd.mpr hc)]
  rw [hstep d a, hstep (c * d) (c * a)]
  by_cases ha : Even a
  · simp only [if_pos ha, if_pos (hpar.mpr ha)]
    obtain ⟨b, hb⟩ := ha
    rw [hb, Nat.mul_add]
    have hleft : (b + b) / 2 = b := by omega
    have hright : (c * b + c * b) / 2 = c * b := by omega
    rw [hleft, hright]
  · simp only [if_neg ha, if_neg (ha ∘ hpar.mp)]
    ring

private theorem hits_odd
    (hstep : ∀ d a, step d a = if Even a then a / 2 else 3 * a + d)
    (d a : ℕ) (ha : 0 < a) :
    ∃ j : ℕ, ¬ Even ((step d)^[j] a) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases he : Even a
    · have hhalf : 0 < a / 2 := by obtain ⟨b, hb⟩ := he; omega
      have hlt : a / 2 < a := by omega
      obtain ⟨j, hj⟩ := ih (a / 2) hlt hhalf
      refine ⟨j + 1, ?_⟩
      rw [iterate_succ_apply, hstep, if_pos he]
      exact hj
    · exact ⟨0, he⟩

private theorem strip_threes
    (hstep : ∀ d a, step d a = if Even a then a / 2 else 3 * a + d)
    (d : ℕ) (hd : 0 < d) (a : ℕ) (ha : 0 < a) :
    ∃ k e b t : ℕ, d = 3 ^ k * e ∧ ¬ 3 ∣ e ∧
      (step d)^[t] a = 3 ^ k * b := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    by_cases hdiv : 3 ∣ d
    · obtain ⟨e, rfl⟩ := hdiv
      have he : 0 < e := by omega
      have he' : e < 3 * e := by omega
      obtain ⟨j, hj⟩ := hits_odd step hstep (3 * e) a ha
      let b := (step (3 * e))^[j] a + e
      have hb : 0 < b := by dsimp [b]; omega
      have hnext : (step (3 * e))^[j + 1] a = 3 * b := by
        rw [iterate_succ_apply', hstep, if_neg hj]
        dsimp [b]
        ring
      obtain ⟨k, f, v, t, hfactor, hf, ht⟩ := ih e he' he b hb
      refine ⟨k + 1, f, v, t + (j + 1), ?_, hf, ?_⟩
      · calc
          3 * e = 3 * (3 ^ k * f) := congrArg (3 * ·) hfactor
          _ = 3 ^ (k + 1) * f := by rw [pow_succ]; ac_rfl
      · rw [iterate_add_apply, hnext, ← (scale_semiconj step hstep (by decide : Odd 3) e).iterate_right t b,
          ht, pow_succ]
        change 3 * (3 ^ k * v) = (3 ^ k * 3) * v
        ac_rfl
    · exact ⟨0, d, a, 0, by simp, hdiv, by simp⟩

end

private theorem repetition_of_bounded_visits (f : ℕ → ℕ) (a B : ℕ)
    (h : ∀ t : ℕ, ∃ j : ℕ, t ≤ j ∧ f^[j] a ≤ B) :
    ∃ i j : ℕ, i < j ∧ f^[i] a = f^[j] a := by
  have hinf : ({j : ℕ | f^[j] a ≤ B} : Set ℕ).Infinite := by
    intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    obtain ⟨j, hj, hjB⟩ := h (M + 1)
    have hle : j ≤ M := hM hjB
    omega
  obtain ⟨i, hi, j, hj, hij, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo
    (t := Set.Iic B) (fun _ hi => hi) (Set.finite_Iic B)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨i, j, hlt, heq⟩
  · exact ⟨j, i, hlt, heq.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393997.main := by
  intro h1 h2 n
  let step (d a : ℕ) := if Even a then a / 2 else 3 * a + d
  have hstep (d a : ℕ) : step d a = if Even a then a / 2 else 3 * a + d := rfl
  let d := 2 * n + 1
  have hd : Odd d := ⟨n, rfl⟩
  have hcycle : ∃ i j : ℕ, i < j ∧ (step d)^[i] n = (step d)^[j] n := by
    by_cases hdiv : 3 ∣ d
    · have hn : 0 < n := by dsimp [d] at hdiv; omega
      have hdpos : 0 < d := by omega
      obtain ⟨k, e, a, t, hfactor, he, ht⟩ := strip_threes step hstep d hdpos n hn
      have hk : 0 < k := by
        by_contra h
        have hz : k = 0 := by omega
        apply he
        have hde : d = e := by simpa [hz] using hfactor
        exact hde ▸ hdiv
      have hsodd : Odd (3 ^ k : ℕ) := by
        rw [hfactor, Nat.odd_mul] at hd
        exact hd.1
      obtain ⟨B, hB⟩ := h2 n k e a hk hfactor he ⟨t, ht⟩
      obtain ⟨i, j, hij, heq⟩ := repetition_of_bounded_visits (step e) a B hB
      refine ⟨i + t, j + t, by omega, ?_⟩
      rw [iterate_add_apply, iterate_add_apply, ht]
      have hs := scale_semiconj step hstep hsodd e
      rw [hfactor, ← hs.iterate_right i a, ← hs.iterate_right j a, heq]
    · obtain ⟨B, hB⟩ := h1 n hdiv
      exact repetition_of_bounded_visits (step d) n B hB
  obtain ⟨i, j, hij, heq⟩ := hcycle
  refine ⟨i, j, hij, ?_⟩
  have hcast : (d : ℚ) = 2 * (n : ℚ) + 1 := by norm_num [d]
  rw [← hcast]
  have hs := lattice_semiconj step hstep hd
  rw [← hs.iterate_right i n, ← hs.iterate_right j n, heq]

end OMA.R_oeis_a393997_R1
