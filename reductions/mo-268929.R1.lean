import OMAStatements.S_mo_268929

-- Credit: @para1lel

namespace OMA.R_mo_268929_R1

open OMA.S_mo_268929

private theorem valid_start {n : ℕ} (hn : 2 ≤ omega n) : 1 < n ∧ ¬ n.Prime := by
  constructor
  · by_contra! h
    interval_cases n <;> simp [omega] at hn
  · intro hp
    simpa [omega, hp.primeFactors] using hn

private theorem bounded_next {a : ℕ}
    (h : ∃ b, a < b ∧ b < 2 * a ∧ omega b = omega a) :
    next a = sInf {b : ℕ | a < b ∧ b < 2 * a ∧ omega b = omega a} := by
  obtain ⟨b, hab, hb, he⟩ := h
  have hMem : b ∈ {c : ℕ | a < c ∧ omega c = omega a} := ⟨hab, he⟩
  change sInf {c : ℕ | a < c ∧ omega c = omega a} = _
  have hs := Nat.sInf_mem ⟨b, hMem⟩
  have hlt := (Nat.sInf_le hMem).trans_lt hb
  apply le_antisymm
  · have hRestr : {c : ℕ | a < c ∧ c < 2 * a ∧ omega c = omega a}.Nonempty :=
      ⟨b, hab, hb, he⟩
    have hLeast := Nat.sInf_mem hRestr
    exact Nat.sInf_le (show sInf {c : ℕ | a < c ∧ c < 2 * a ∧ omega c = omega a} ∈
      {c : ℕ | a < c ∧ omega c = omega a} from ⟨hLeast.1, hLeast.2.2⟩)
  · exact Nat.sInf_le (show sInf {c : ℕ | a < c ∧ omega c = omega a} ∈
      {c : ℕ | a < c ∧ c < 2 * a ∧ omega c = omega a} from ⟨hs.1, hlt, hs.2⟩)

/-- A number with at least two prime factors has a successor of the same
prime-factor count before twice the original number. -/
def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ omega a → ∃ b : ℕ, a < b ∧ b < 2 * a ∧ omega b = omega a

/-- There are arbitrarily long finite certificates using only bounded searches
for successor candidates, with a uniform upper bound on the starting value. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ k : ℕ, ∃ l : List ℕ, l.length = k + 1 ∧ l.getD 0 0 ≤ M ∧
    (∀ i ≤ k, 2 ≤ omega (l.getD i 0)) ∧
    ∀ i < k,
      let a := l.getD i 0
      l.getD (i + 1) 0 = a + sInf {b : ℕ | a < b ∧ b < 2 * a ∧ omega b = omega a}

theorem main : H1 → H2 → type_of% @OMA.S_mo_268929.main := by
  classical
  intro hNearby hLists
  obtain ⟨M, hLists⟩ := hLists
  by_cases hExists : ∃ n ≤ M, ∀ i : ℕ, 2 ≤ omega (step^[i] n)
  · obtain ⟨n, _, hn⟩ := hExists
    obtain ⟨hGt, hComp⟩ := valid_start (hn 0)
    exact ⟨n, hGt, hComp, hn⟩
  have hStop (n : ℕ) (hn : n ≤ M) : ∃ i : ℕ, omega (step^[i] n) < 2 := by
    by_contra! h
    exact hExists ⟨n, hn, h⟩
  let seeds := Finset.range (M + 1)
  let hit (n : ℕ) := if hn : n ≤ M then (hStop n hn).choose else 0
  let K := seeds.sup hit
  have hHit (n : ℕ) (hn : n ≤ M) : omega (step^[hit n] n) < 2 := by
    simp only [hit, dif_pos hn]
    exact (hStop n hn).choose_spec
  obtain ⟨l, _, hRoot, hSafe, hNext⟩ := hLists K
  let n := l.getD 0 0
  have hTrack : ∀ i ≤ K, l.getD i 0 = step^[i] n := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      have hLess : i < K := by omega
      have hSparse := hNearby _ (hSafe i hLess.le)
      rw [hNext i hLess, ← bounded_next hSparse, Function.iterate_succ_apply']
      change step (l.getD i 0) = step (step^[i] n)
      exact congrArg step (ih hLess.le)
  have hBound : hit n ≤ K := Finset.le_sup (f := hit)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hRoot))
  have hGood := hSafe (hit n) hBound
  rw [hTrack (hit n) hBound] at hGood
  exact ((not_lt_of_ge hGood) (hHit n hRoot)).elim

end OMA.R_mo_268929_R1
