import OMAStatements.S_oeis_a282539

-- Reduction oeis-a282539.R1 of A282539: a(1)=1, a(n) is the smallest integer not included earlier such that a(n)*a(n-1)-1 and a(n)*a(n-1)+1 are twin primes.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a282539_R1

/-- There are infinitely many midpoints of pairs of twin primes. -/
def H1 : Prop := {m : ℕ | (m - 1).Prime ∧ (m + 1).Prime}.Infinite

/-- If the twin-prime midpoints in the zero residue class modulo a factorial are
finite, then the entire set of twin-prime midpoints is finite. -/
def H2 : Prop := ∀ n : ℕ,
  {m : ℕ | (m - 1).Prime ∧ (m + 1).Prime ∧ n.factorial ∣ m}.Finite →
    {m : ℕ | (m - 1).Prime ∧ (m + 1).Prime}.Finite

private theorem exists_least_next (x : ℕ) (hx : 0 < x) (used : Finset ℕ)
    (hmultiples : {m : ℕ | (m - 1).Prime ∧ (m + 1).Prime ∧ x.factorial ∣ m}.Infinite) :
    ∃ k, IsLeast {k : ℕ | 0 < k ∧ k ∉ used ∧
      (k * x - 1).Prime ∧ (k * x + 1).Prime} k := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ k ∉ used ∧
      (k * x - 1).Prime ∧ (k * x + 1).Prime := by
    obtain ⟨m, ⟨hp, hq, hd⟩, hbound⟩ := hmultiples.exists_gt (used.sup id * x)
    obtain ⟨k, rfl⟩ := (Nat.dvd_factorial hx le_rfl).trans hd
    have hgt : used.sup id < k := by
      by_contra! hk
      exact (not_lt_of_ge (Nat.mul_le_mul_right x hk)) (by simpa only [Nat.mul_comm x k] using hbound)
    refine ⟨k, by omega, fun hk => (not_le_of_gt hgt) (Finset.le_sup (f := id) hk), ?_, ?_⟩
    · simpa only [Nat.mul_comm x k] using hp
    · simpa only [Nat.mul_comm x k] using hq
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282539.main := by
  classical
  intro h₁ h₂
  have chooseNext (n : ℕ) (f : Fin (n + 1) → ℕ) (hf : ∀ i, 0 < f i) :
      ∃ k, IsLeast {k : ℕ | 0 < k ∧ k ∉ Finset.univ.image f ∧
        (k * f (Fin.last n) - 1).Prime ∧ (k * f (Fin.last n) + 1).Prime} k :=
    exists_least_next _ (hf _) _ (mt (h₂ _) h₁)
  let next (n : ℕ) (f : Fin (n + 1) → ℕ) (hf : ∀ i, 0 < f i) :=
    Classical.choose (chooseNext n f hf)
  have next_spec (n : ℕ) (f : Fin (n + 1) → ℕ) (hf : ∀ i, 0 < f i) :=
    Classical.choose_spec (chooseNext n f hf)
  -- At stage n the prefix contains exactly the first n + 1 terms.
  let history : (n : ℕ) → {f : Fin (n + 1) → ℕ // ∀ i, 0 < f i} :=
    Nat.rec ⟨fun _ => 1, fun _ => Nat.zero_lt_one⟩ fun n prev =>
      ⟨Fin.snoc prev.1 (next n prev.1 prev.2), by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using (next_spec n prev.1 prev.2).1.1
        · simpa only [Fin.snoc_castSucc] using prev.2 j⟩
  let a (n : ℕ) := (history n).1 (Fin.last n)
  have agree (n i : ℕ) (hi : i ≤ n) : (history n).1 ⟨i, by omega⟩ = a i := by
    induction n with
    | zero =>
      have heq : i = 0 := by omega
      subst i
      rfl
    | succ n ih =>
      by_cases heq : i = n + 1
      · subst i
        rfl
      · have hin : i ≤ n := by omega
        change Fin.snoc (α := fun _ => ℕ) (history n).1 (next n (history n).1 (history n).2)
          ((⟨i, by omega⟩ : Fin (n + 1)).castSucc) = _
        simpa only [Fin.snoc_castSucc] using ih hin
  refine ⟨a, rfl, fun n => ?_⟩
  have hnext : a (n + 1) = next n (history n).1 (history n).2 := by
    change Fin.snoc (α := fun _ => ℕ) (history n).1 (next n (history n).1 (history n).2)
      (Fin.last (n + 1)) = _
    rw [Fin.snoc_last]
  have unused (k : ℕ) : k ∉ Finset.univ.image (history n).1 ↔ ∀ i ≤ n, a i ≠ k := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    constructor
    · intro h i hi
      simpa only [agree n i hi] using h ⟨i, by omega⟩
    · intro h i hki
      have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
      exact h i hi ((agree n i hi).symm.trans hki)
  rw [hnext]
  change IsLeast {k : ℕ | 0 < k ∧ (∀ i ≤ n, a i ≠ k) ∧
    (k * (history n).1 (Fin.last n) - 1).Prime ∧ (k * (history n).1 (Fin.last n) + 1).Prime} _
  simpa only [unused, next] using next_spec n (history n).1 (history n).2

/-- Any infinite greedy sequence already supplies unbounded twin-prime midpoints. -/
theorem unbounded_twin_midpoints_of_greedy (h : type_of% @OMA.S_oeis_a282539.main) : H1 := by
  obtain ⟨a, ha₀, ha⟩ := h
  have hlt (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j => exact (ha j).1.2.1 i (Nat.le_of_lt_succ hij)
  have hinj : Function.Injective a := by
    intro i j heq
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hlt i j hij heq).elim
    · exact hij
    · exact (hlt j i hji heq.symm).elim
  rw [H1, Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective hinj).exists_gt b
  have hpos : 1 ≤ a (n + 1) := (ha n).1.1
  exact ⟨a (n + 1) * a n, (ha n).1.2.2,
    hn.trans_le (by simpa only [one_mul] using Nat.mul_le_mul_right (a n) hpos)⟩

end OMA.R_oeis_a282539_R1
