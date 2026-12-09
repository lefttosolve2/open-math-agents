import OMAReductions.R_oeis_a309791_R1

/-! Separate the cycle and escape cases of the expanding-map conjecture.
The first hypothesis measures all possible infinite starting values in arbitrary
intervals. Its companion proof uses an exact ternary residue count and allows
unbounded labels. The finite-cycle hypothesis likewise permits all labels.
The escape hypothesis concerns injective paths with a fixed finite label set
whose ranges obey the resulting uniform sparsity bound. -/

namespace OMA.R_oeis_a309791_R1_H2_R1

open Filter OMA.S_oeis_a309791

/-- Unrestricted infinite starts occupy a sparse subset of every interval. -/
def H1 : Prop := by
  classical
  exact ∀ start width : ℕ, 1 ≤ width →
    (((Finset.Ioc start (start+width)).filter (fun x => ∃ c : ℕ → ℕ, c 0=x ∧
      ∀ n, ∃ i, MapsTo i (c n) (c (n+1)))).card : ℝ) ≤
    (1+Real.sqrt 2) * (width : ℝ)^(Real.log (1+Real.sqrt 2)/Real.log 3)

/-- Every nonempty closed segment has a failed step. -/
def H2 : Prop :=
  ∀ (c : ℕ → ℕ) (p : ℕ), 0 < p → c p = c 0 →
    ∃ j < p, ∀ i, ¬MapsTo i (c j) (c (j+1))

/-- An injective path escaping to infinity with a uniformly sparse range
cannot take every step from one finite label set. -/
def H3 : Prop := by
  classical
  exact ∀ (maps : Finset ℕ) (c : ℕ → ℕ), Function.Injective c → Tendsto c atTop atTop →
    (∀ start width : ℕ, 1 ≤ width →
      (((Finset.Ioc start (start+width)).filter (fun x => x ∈ Set.range c)).card : ℝ)
      ≤ (1+Real.sqrt 2) * (width : ℝ)^(Real.log (1+Real.sqrt 2)/Real.log 3)) →
    ∃ n, ∀ i ∈ maps, ¬MapsTo i (c n) (c (n+1))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a309791_R1.H2 := by
  classical
  intro sparse cycles escape maps _ hyp
  obtain ⟨c,h⟩ := hyp
  have unrestricted (n) : ∃ i, MapsTo i (c n) (c (n+1)) := by
    obtain ⟨i,_,hi⟩ := h n
    exact ⟨i,hi⟩
  have noRepeat {n m : ℕ} (lt : n < m) (eq : c n = c m) : False := by
    have close : (fun j => c (n+j)) (m-n) = (fun j => c (n+j)) 0 := by
      simpa [Nat.add_sub_of_le lt.le] using eq.symm
    obtain ⟨j,_,hj⟩ := cycles (fun j => c (n+j)) (m-n) (by omega) close
    obtain ⟨i,hi⟩ := unrestricted (n+j)
    exact hj i (by simpa [Nat.add_assoc] using hi)
  have inj : Function.Injective c := by
    intro n m eq
    rcases lt_trichotomy n m with lt|he|gt
    · exact (noRepeat lt eq).elim
    · exact he
    · exact (noRepeat gt eq.symm).elim
  have lim : Tendsto c atTop atTop := by simpa [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  have bound (start width : ℕ) (hw : 1 ≤ width) :
      (((Finset.Ioc start (start+width)).filter (fun x => x ∈ Set.range c)).card : ℝ)
      ≤ (1+Real.sqrt 2) * (width : ℝ)^(Real.log (1+Real.sqrt 2)/Real.log 3) := by
    apply le_trans _ (sparse start width hw)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨mem,⟨k,rfl⟩⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨mem, fun j => c (k+j), by simp, ?_⟩
    intro j
    simpa [Nat.add_assoc] using unrestricted (k+j)
  obtain ⟨n,hn⟩ := escape maps c inj lim bound
  obtain ⟨i,im,hi⟩ := h n
  exact hn i im hi

end OMA.R_oeis_a309791_R1_H2_R1
