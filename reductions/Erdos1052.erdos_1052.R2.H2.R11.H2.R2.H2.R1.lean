import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2

/-! Decompose prime orbits into maximal runs of binary halvings. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2_H2_R1

private lemma count_blocks (f : ℕ → ℕ) (B : ℕ)
    (runs : ∀ s n, (∀ i < n, f (s+i) = 1) → s+n ≤ m → n ≤ B) :
    m ≤ (((Finset.range m).filter (fun i => f i ≠ 1)).card+1)*(B+1) := by
  classical
  by_cases h : ∃ j < m, f j ≠ 1
  · let T := (Finset.range m).filter (fun i => f i ≠ 1)
    have ne : T.Nonempty := by simpa [T, Finset.Nonempty] using h
    let j := T.max' ne
    have mem := T.max'_mem ne
    have hj : j < m := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
    have tail := runs (j+1) (m-(j+1)) (by
      intro i hi
      by_contra bad
      have hm : j+1+i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),bad⟩
      have := T.le_max' _ hm
      change j+1+i ≤ j at this
      omega) (by omega)
    have prev := count_blocks (m := j) f B (fun s n hr hn => runs s n hr (by omega))
    let U := (Finset.range j).filter (fun i => f i ≠ 1)
    have sub : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨by
      intro i hi
      obtain ⟨hr,hf⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hr) hj),hf⟩, by
      intro eq
      have hu : j ∈ U := eq ▸ mem
      exact (lt_irrefl j) (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)⟩
    have card := Finset.card_lt_card sub
    change j ≤ (U.card+1)*(B+1) at prev
    change m ≤ (T.card+1)*(B+1)
    have bound := Nat.mul_le_mul_right (B+1) card
    change (U.card+1)*(B+1) ≤ T.card*(B+1) at bound
    rw [Nat.succ_mul]
    omega
  · have hb := runs 0 m (by intro i hi; simpa using (by by_contra hf; exact h ⟨i,hi,hf⟩ : f i = 1)) (by omega)
    rw [Nat.succ_mul]
    omega
termination_by m

/-- Count only the steps which interrupt a run of binary halvings. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∀ K : ℕ, ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ∀ q ∈ S, ∀ m : ℕ,
        (∀ i < m, let r := (fun x : ℕ => ordCompl[2] (1+x))^[i] q
                  r ∈ S ∧ (1+r).factorization 2 ≤ K) →
        ((Finset.range m).filter fun i =>
          (1+(fun x : ℕ => ordCompl[2] (1+x))^[i] q).factorization 2 ≠ 1).card ≤ L

/-- Bound the length of translated geometric progressions contained in the support. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ∀ t n : ℕ, (∀ j < n, 1 + 2^j*t ∈ S) → n ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2.H2 := by
  intro sparse geom c hc powerful other K
  obtain ⟨A,hA⟩ := sparse c hc powerful other K
  obtain ⟨B,hB⟩ := geom c hc powerful other
  refine ⟨(A+1)*(B+1), ?_⟩
  intro a S b u ha hsize sub hp bal q hq m orbit
  let r := fun i => (fun x : ℕ => ordCompl[2] (1+x))^[i] q
  let f := fun i => (1+r i).factorization 2
  have events := hA a S ha hsize sub hp bal q hq m orbit
  apply le_trans (count_blocks f B ?_) (Nat.mul_le_mul_right _ (Nat.add_le_add_right events 1))
  intro s n ones inside
  cases n with
  | zero => omega
  | succ k =>
    let t := r (s+k)-1
    apply hB a S ha hsize sub hp bal t (k+1)
    intro j hj
    have repr (i : ℕ) (hi : i ≤ k) : 1+2^i*t = r (s+k-i) := by
      induction i with
      | zero =>
        have mem := (orbit (s+k) (by omega)).1
        have lo := (Finset.mem_Icc.mp (sub mem)).1
        change 3 ≤ r (s+k) at lo
        simp [t]
        omega
      | succ i ih =>
        let l := s+k-(i+1)
        have hl : l = s+(k-(i+1)) := by dsimp [l]; omega
        have one : (1+r l).factorization 2 = 1 := hl ▸ ones _ (by omega)
        have step : 2 * r (l+1) = 1+r l := by
          have e := Nat.ordProj_mul_ordCompl_eq_self (1+r l) 2
          change 2^(1+r l).factorization 2 * ordCompl[2] (1+r l) = _ at e
          have next : r (l+1) = ordCompl[2] (1+r l) := Function.iterate_succ_apply' _ _ _
          rw [next]
          calc
            2 * ordCompl[2] (1+r l) = 2^(1+r l).factorization 2 * ordCompl[2] (1+r l) := by rw [one,pow_one]
            _ = _ := e
        have idx : l+1 = s+k-i := by dsimp [l]; omega
        rw [idx, ← ih (by omega)] at step
        change 1+2^(i+1)*t = r l
        rw [pow_succ]
        nlinarith
    rw [repr j (by omega)]
    exact (orbit _ (by omega)).1

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2_H2_R1
