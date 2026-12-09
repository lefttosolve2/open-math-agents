import OMAStatements.S_oeis_a175402

-- Credit: @sunidhiashtekar
namespace OMA.R_oeis_a175402_R2
open OMA.S_oeis_a175402

-- The digit-fold identity also appears in upstream reduction R1.
private theorem fold_power (l : List ℕ) (b : ℕ) : l.foldl (· ^ ·) b = b ^ l.prod := by
  induction l generalizing b with
  | nil => simp
  | cons d ds ih => simp [ih, pow_mul]

private theorem zero_step {n : ℕ} (hz : 0 ∈ Nat.digits 10 n) : step n = 1 := by
  have hn : n ≠ 0 := by rintro rfl; simp at hz
  have hlast := Nat.getLast_digit_ne_zero 10 hn
  have hmem := List.mem_reverse.mpr hz
  unfold step
  cases h : (Nat.digits 10 n).reverse with
  | nil => simp [h] at hmem
  | cons b ds =>
    have hb : b ≠ 0 := by
      have he := congrArg List.reverse h
      simp only [List.reverse_reverse, List.reverse_cons] at he
      simpa [he] using hlast
    have ht : 0 ∈ ds := by simpa [h, Ne.symm hb] using hmem
    change ds.foldl (· ^ ·) b = 1
    rw [fold_power, List.prod_eq_zero ht, pow_zero]

private theorem suffix_subset (w n : ℕ) : Nat.digits 10 (n % 10^w) ⊆ Nat.digits 10 n := by
  let r := n % 10^w
  let q := n / 10^w
  have hl : (Nat.digits 10 r).length ≤ w :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have eq : r + 10^w * q = n := Nat.mod_add_div _ _
  by_cases hq : q = 0
  · have : r = n := by simpa [hq] using eq
    change Nat.digits 10 r ⊆ _
    rw [this]
    exact fun _ hx => hx
  · have hh := Nat.digits_append_zeroes_append_digits (b := 10) (m := q) (n := r)
         (k := w - (Nat.digits 10 r).length) (by decide) (Nat.pos_of_ne_zero hq)
    rw [Nat.add_sub_of_le hl, eq] at hh
    change Nat.digits 10 r ⊆ _
    rw [← hh]
    intro x hx
    simp [hx]

theorem zero_in_suffix {b e w : ℕ} (hz : 0 ∈ Nat.digits 10 (b^e % 10^w)) : step (b^e) = 1 :=
  zero_step (suffix_subset w _ hz)

private theorem padded_zero {n : ℕ} (hn : 100000 ≤ n)
    (hz : 0 ∈ Nat.digits 10 (n % 100000) ∨ n % 100000 < 10000) : step n = 1 := by
  apply zero_step
  rcases hz with hz | hr
  · exact suffix_subset 5 n hz
  let r := n % 100000
  let q := n / 100000
  have hl : (Nat.digits 10 r).length ≤ 4 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hr
  have eq : r + 10^5 * q = n := Nat.mod_add_div _ _
  have hh := Nat.digits_append_zeroes_append_digits (b := 10) (m := q) (n := r)
    (k := 5 - (Nat.digits 10 r).length) (by decide) (Nat.div_pos hn (by decide))
  rw [Nat.add_sub_of_le (by omega : (Nat.digits 10 r).length ≤ 5), eq] at hh
  rw [← hh]
  have hmem : 0 ∈ List.replicate (5-(Nat.digits 10 r).length) 0 := by simp [show 5-(Nat.digits 10 r).length ≠ 0 by omega]
  simp [hmem]

/-- Every positive multiple of 2500 forces a zero among the last five digits for all eight bases. -/
theorem multiple_collapse (b : Fin 10) (hb : 2 ≤ b.val) {e : ℕ} (he : 0 < e) (hd : 2500 ∣ e) :
    step (b.val^e) = 1 := by
  let M := 100000
  let r := b.val^2500 % M
  have hr : r = b.val^2500 % M := rfl
  have tab : ∀ c : Fin 10, 2 ≤ c.val →
    let x := c.val^2500 % 100000
    (x*x%100000*x)%100000 = x ∧
    (0 ∈ Nat.digits 10 x ∨ x < 10000) ∧
    (0 ∈ Nat.digits 10 (x*x%100000) ∨ x*x%100000 < 10000) := by decide +kernel
  obtain ⟨cycle, first, second⟩ := tab b hb
  change (r*r%M*r)%M = r at cycle
  obtain ⟨q,rfl⟩ := hd
  have residues (j : ℕ) : (b.val^(2500*(j+1)))%M = r ∨
      (b.val^(2500*(j+1)))%M = r*r%M := by
    induction j with
    | zero => exact Or.inl (by simpa using hr.symm)
    | succ j ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ← hr]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, cycle])
  obtain ⟨j,rfl⟩ : ∃ j, q = j + 1 := ⟨q-1, by omega⟩
  apply padded_zero
  · calc 100000 ≤ 2^17 := by decide
         _ ≤ b.val^17 := Nat.pow_le_pow_left hb _
         _ ≤ b.val^(2500*(j+1)) := Nat.pow_le_pow_right (by omega) (by omega)
  · rcases residues j with h | h
    · change _ % 100000 = r at h
      rw [h]
      exact first
    · change _ % 100000 = r*r%100000 at h
      rw [h]
      exact second

/-- A possible obstruction must be a digit-product exponent outside the checked box,
not divisible by 2500, and survive the low-digit test. -/
def H1 : Prop := ∀ (b : Fin 10) (e : ℕ), 2 ≤ b.val →
  (∃ ds : List ℕ, (∀ d ∈ ds, d < 10) ∧ ds.prod = e) →
  (¬ ∃ u : Fin 17, ∃ v : Fin 12, ∃ w : Fin 8, ∃ z : Fin 7,
    e = 2^u.val * 3^v.val * 5^w.val * 7^z.val) →
  ¬ 2500 ∣ e → 0 ∉ Nat.digits 10 (b.val^e % 10^192) →
  ∃ t ≤ 3, step^[t] (b.val^e) < 10

/-- The three remaining steps for 11,424 smooth exponents per digit. -/
def H2 : Prop := ∀ b : Fin 10, ∀ u : Fin 17, ∀ v : Fin 12, ∀ w : Fin 8, ∀ z : Fin 7,
  ∃ t ≤ 3, step^[t] (b.val ^ (2^u.val * 3^v.val * 5^w.val * 7^z.val)) < 10

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a175402.main := by
  intro outside box
  constructor
  · intro n
    cases h : (Nat.digits 10 n).reverse with
    | nil => exact ⟨1, by decide, by simp [step, h]⟩
    | cons b ds =>
      have digitsBound (d : ℕ) (hd : d ∈ b :: ds) : d < 10 :=
        Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp (h ▸ hd))
      have hb := digitsBound b (.head _)
      have first : step n = b^ds.prod := by
        unfold step
        rw [h]
        exact fold_power _ _
      have hits : ∃ t ≤ 3, step^[t] (b^ds.prod) < 10 := by
        by_cases hb2 : 2 ≤ b
        · by_cases he : ds.prod = 0
          · exact ⟨0, by decide, by simp [he]⟩
          by_cases hbox : ∃ u : Fin 17, ∃ v : Fin 12, ∃ w : Fin 8, ∃ z : Fin 7,
              ds.prod = 2^u.val * 3^v.val * 5^w.val * 7^z.val
          · obtain ⟨u,v,w,z,eq⟩ := hbox
            rw [eq]
            exact box ⟨b,hb⟩ u v w z
          by_cases hd : 2500 ∣ ds.prod
          · exact ⟨1, by decide, by simp [multiple_collapse ⟨b,hb⟩ hb2 (Nat.pos_of_ne_zero he) hd]⟩
          by_cases hz : 0 ∈ Nat.digits 10 (b^ds.prod % 10^192)
          · exact ⟨1, by decide, by simp [zero_in_suffix hz]⟩
          exact outside ⟨b,hb⟩ ds.prod hb2 ⟨ds, fun d hd => digitsBound d (.tail _ hd), rfl⟩ hbox hd hz
        · refine ⟨0, by decide, ?_⟩
          change b^ds.prod < 10
          calc b^ds.prod ≤ 1^ds.prod := Nat.pow_le_pow_left (by omega) _
               _ < 10 := by simp
      obtain ⟨t, ht, hd⟩ := hits
      exact ⟨t+1, by omega, by rwa [Function.iterate_succ_apply, first]⟩
  · refine ⟨29, ?_⟩
    intro k hk
    interval_cases k <;> decide

end OMA.R_oeis_a175402_R2
