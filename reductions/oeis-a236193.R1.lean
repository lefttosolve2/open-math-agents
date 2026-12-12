import OMAStatements.S_oeis_a236193

/-!
The simultaneous primality conditions have complementary square residues modulo
five. The exact lists of forbidden ratios are certified for six moduli. The only
term through 41 is 3, verified using a checked consecutive-prime table.
-/

namespace OMA.R_oeis_a236193_R1

private noncomputable def indexedPrime (p : ℕ) : ℕ := Nat.nth Nat.Prime (p - 1)

private def leftForm (p q : ℕ) : ℕ := q ^ 2 + (2 * p) ^ 2
private def rightForm (p q : ℕ) : ℕ := p ^ 2 + (2 * q) ^ 2

private def terms : Set ℕ :=
  {p | p.Prime ∧ (leftForm p (indexedPrime p)).Prime ∧ (rightForm p (indexedPrime p)).Prime}

private def filters : List (ℕ × List ℕ) :=
  [(5, [1, 4]), (13, [3, 4, 9, 10]), (17, [2, 8, 9, 15]),
    (29, [5, 6, 23, 24]), (37, [3, 12, 25, 34]), (41, [16, 18, 23, 25])]

private def blocked (m : ℕ) (ratios : List ℕ) (x y : ℕ) : Bool :=
  ratios.any fun r => decide (y = r * x % m)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem table_exact {m : ℕ} {rs : List ℕ} (hm : (m, rs) ∈ filters) :
    ∀ x y : Fin m, x.val ≠ 0 →
      (blocked m rs x y = true ↔ m ∣ leftForm x y ∨ m ∣ rightForm x y) := by
  simp only [filters, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm | hm <;> cases hm <;> decide

private theorem mod_left (m p q : ℕ) : leftForm (p % m) (q % m) ≡ leftForm p q [MOD m] := by
  exact ((Nat.mod_modEq q m).pow 2).add (((Nat.mod_modEq p m).mul_left 2).pow 2)

private theorem mod_right (m p q : ℕ) : rightForm (p % m) (q % m) ≡ rightForm p q [MOD m] :=
  mod_left m q p

/-- A listed ratio is exactly an obstruction to both forms being coprime to this modulus. -/
theorem forbidden_ratio_iff {m p q : ℕ} {rs : List ℕ} (hm : (m, rs) ∈ filters)
    (hm0 : 0 < m) (hp : p % m ≠ 0) :
    blocked m rs (p % m) (q % m) = true ↔ m ∣ leftForm p q ∨ m ∣ rightForm p q := by
  let x : Fin m := ⟨p % m, Nat.mod_lt _ hm0⟩
  let y : Fin m := ⟨q % m, Nat.mod_lt _ hm0⟩
  have hl : m ∣ leftForm (p % m) (q % m) ↔ m ∣ leftForm p q := by
    simp only [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (mod_left m p q).symm.trans h, fun h => (mod_left m p q).trans h⟩
  have hr : m ∣ rightForm (p % m) (q % m) ↔ m ∣ rightForm p q := by
    simp only [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (mod_right m p q).symm.trans h, fun h => (mod_right m p q).trans h⟩
  exact (table_exact hm x y hp).trans (or_congr hl hr)

private def admissible (p q : ℕ) : Prop :=
  ∀ m rs, (m, rs) ∈ filters → blocked m rs (p % m) (q % m) = false

private theorem filter_bounds {m : ℕ} {rs : List ℕ} (hm : (m, rs) ∈ filters) :
    1 < m ∧ m ≤ 41 := by
  simp only [filters, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm | hm <;> cases hm <;> decide

private theorem avoids_small_divisor {m p : ℕ} (hp : p.Prime) (hm : 1 < m) (hlt : m < p) :
    ¬ m ∣ p := fun hd => (hp.eq_one_or_self_of_dvd m hd).elim (by omega) (by omega)

private theorem admissible_of_mem {p : ℕ} (hp : p ∈ terms) (h41 : 41 < p) :
    admissible p (indexedPrime p) := by
  intro m rs hm
  have hbound := filter_bounds hm
  have hp0 : p % m ≠ 0 := fun h =>
    avoids_small_divisor hp.1 hbound.1 (hbound.2.trans_lt h41) (Nat.dvd_of_mod_eq_zero h)
  cases h : blocked m rs (p % m) (indexedPrime p % m)
  · rfl
  exfalso
  have hleft : m < leftForm p (indexedPrime p) := by unfold leftForm; nlinarith [hbound.2]
  have hright : m < rightForm p (indexedPrime p) := by unfold rightForm; nlinarith [hbound.2]
  rcases (forbidden_ratio_iff hm (by omega) hp0).mp h with hd | hd
  · exact avoids_small_divisor hp.2.1 hbound.1 hleft hd
  · exact avoids_small_divisor hp.2.2 hbound.1 hright hd

private theorem five_table : ∀ x y : Fin 5, x.val ≠ 0 → y.val ≠ 0 →
    ¬ 5 ∣ leftForm x y →
    (x.val ^ 2 % 5 = 1 ∧ y.val ^ 2 % 5 = 4) ∨
    (x.val ^ 2 % 5 = 4 ∧ y.val ^ 2 % 5 = 1) := by decide

/-- For a term greater than 41 the two square residues modulo five are complementary. -/
theorem complementary_squares {p : ℕ} (h41 : 41 < p) (hp : p ∈ terms) :
    (p ^ 2 % 5 = 1 ∧ indexedPrime p ^ 2 % 5 = 4) ∨
    (p ^ 2 % 5 = 4 ∧ indexedPrime p ^ 2 % 5 = 1) := by
  let q := indexedPrime p
  have hqp : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hq5 : 5 < q := by
    rw [← Nat.nth_prime_two_eq_five]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega : 2 < p - 1)
  have hp0 : p % 5 ≠ 0 := fun h => avoids_small_divisor hp.1 (by decide) (by omega)
    (Nat.dvd_of_mod_eq_zero h)
  have hq0 : q % 5 ≠ 0 := fun h => avoids_small_divisor hqp (by decide) hq5
    (Nat.dvd_of_mod_eq_zero h)
  have hleft : 5 < leftForm p q := by unfold leftForm; nlinarith
  have hdiv : ¬ 5 ∣ leftForm (p % 5) (q % 5) := fun h => by
    apply avoids_small_divisor hp.2.1 (by decide) hleft
    apply Nat.dvd_of_mod_eq_zero
    exact (mod_left 5 p q).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)
  let x : Fin 5 := ⟨p % 5, Nat.mod_lt _ (by decide)⟩
  let y : Fin 5 := ⟨q % 5, Nat.mod_lt _ (by decide)⟩
  have h := five_table x y hp0 hq0 hdiv
  change ((p % 5) ^ 2 % 5 = 1 ∧ (q % 5) ^ 2 % 5 = 4) ∨
    ((p % 5) ^ 2 % 5 = 4 ∧ (q % 5) ^ 2 % 5 = 1) at h
  rw [(Nat.mod_modEq p 5).pow 2, (Nat.mod_modEq q 5).pow 2] at h
  exact h

private def ranks : Array ℕ := #[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

private def rank (i : ℕ) : ℕ := ranks[i]!

private def link (i : ℕ) : Bool :=
  decide (rank i < rank (i + 1) ∧ (rank (i + 1)).Prime) &&
    (List.range (rank (i + 1) - (rank i + 1))).all fun d =>
      !decide ((rank i + 1 + d).Prime)

set_option maxRecDepth 12000 in
private theorem links : ∀ i : Fin 40, link i = true := by decide

private theorem rank_eq (i : ℕ) (hi : i < 41) : rank i = Nat.nth Nat.Prime i := by
  induction i with
  | zero => rw [Nat.nth_prime_zero_eq_two]; decide
  | succ i ih =>
    have hc := links ⟨i, by omega⟩
    change link i = true at hc
    simp only [link, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
    obtain ⟨⟨hlt, hq⟩, hgap⟩ := hc
    let p := rank i
    let q := rank (i + 1)
    have hgap' : ∀ d < q - (p + 1), ¬(p + 1 + d).Prime := by
      intro d hd hp
      have hf := List.all_eq_true.mp hgap d (List.mem_range.mpr hd)
      rw [decide_eq_true hp] at hf
      exact Bool.noConfusion hf
    have hsplit : p + 1 + (q - (p + 1)) = q := by omega
    have hcount : Nat.count Nat.Prime q = i + 1 := by
      conv_lhs => rw [← hsplit, Nat.count_add]
      rw [Nat.count_iff_forall_not.mpr hgap', add_zero, show p = Nat.nth Nat.Prime i from ih (by omega)]
      exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime i
    exact (Nat.nth_count hq).symm.trans (congrArg (Nat.nth Nat.Prime) hcount)

private def smallDivisors : Array ℕ := #[
  0, 0, 5, 0, 0, 13, 0, 5, 0, 0, 0, 5, 0, 61, 0, 0, 0, 61, 0, 17, 0,
  0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 41, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5]

set_option maxRecDepth 12000 in
private theorem small_check : ∀ p : Fin 42, p.val.Prime → p.val ≠ 3 →
    let d := smallDivisors[p.val]!
    let q := rank (p.val - 1)
    1 < d ∧ ((d ∣ leftForm p q ∧ d < leftForm p q) ∨
      (d ∣ rightForm p q ∧ d < rightForm p q)) := by decide

/-- The exact initial segment through 41. -/
theorem small_terms {p : ℕ} (hp : p ≤ 41) : p ∈ terms ↔ p = 3 := by
  constructor
  · intro hm
    by_contra hne
    have hq : rank (p - 1) = indexedPrime p := rank_eq _ (by omega)
    obtain ⟨hd, hl | hr⟩ := small_check ⟨p, by omega⟩ hm.1 hne
    · exact Nat.not_prime_of_dvd_of_lt (by simpa only [hq] using hl.1) hd
        (by simpa only [hq] using hl.2) hm.2.1
    · exact Nat.not_prime_of_dvd_of_lt (by simpa only [hq] using hr.1) hd
        (by simpa only [hq] using hr.2) hm.2.2
  · rintro rfl
    have hq : indexedPrime 3 = 5 := Nat.nth_prime_two_eq_five
    change Nat.Prime 3 ∧ (leftForm 3 (indexedPrime 3)).Prime ∧ (rightForm 3 (indexedPrime 3)).Prime
    rw [hq]
    decide

private def branch (u v : ℕ) : Set ℕ := {p | p ∈ terms ∧ 41 < p ∧
  admissible p (indexedPrime p) ∧ p ^ 2 % 5 = u ∧ indexedPrime p ^ 2 % 5 = v}

/-- Infinitely many admissible terms with square residues `(1, 4)` modulo five. -/
def H1 : Prop := (branch 1 4).Infinite

/-- Infinitely many admissible terms with square residues `(4, 1)` modulo five. -/
def H2 : Prop := (branch 4 1).Infinite

private theorem terms_eq : terms = {3} ∪ (branch 1 4 ∪ branch 4 1) := by
  ext p
  constructor
  · intro hp
    by_cases h41 : p ≤ 41
    · exact Or.inl ((small_terms h41).mp hp)
    have hgt : 41 < p := by omega
    have hadm := admissible_of_mem hp hgt
    rcases complementary_squares hgt hp with h | h
    · exact Or.inr (Or.inl ⟨hp, hgt, hadm, h⟩)
    · exact Or.inr (Or.inr ⟨hp, hgt, hadm, h⟩)
  · rintro (h | h | h)
    · exact (small_terms (by change p = 3 at h; omega)).mpr h
    · exact h.1
    · exact h.1

/-- One of the two residue branches is infinite exactly when the original sequence is infinite. -/
theorem iff_branches : terms.Infinite ↔ H1 ∨ H2 := by
  rw [terms_eq, Set.infinite_union, Set.infinite_union]
  simp [H1, H2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236193.main := by
  intro h1 _
  exact iff_branches.mpr (Or.inl h1)

end OMA.R_oeis_a236193_R1
