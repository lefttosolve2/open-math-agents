import OMAStatements.S_oeis_a263321

/-!
Use the half-values of the even sequence φ(k)π(k²), as in desk notes #690856
and #2443892. An odd modulus acts directly on the half-values. An even
modulus 2e acts through e, so for e odd it loses to e itself. Thus the
only possible competitors to an odd witness below the quadratic cut-off
come from even e with 2e at most n².

The exceptional minimum at seven was observed and verified in #2443892.
Here it follows by a finite test of the original residue maps. The final
converse shows that neither of the remaining search conditions needs a
stronger number-theoretic conjecture.
-/

namespace OMA.R_oeis_a263321_R1

open OMA.S_oeis_a263321

set_option maxHeartbeats 2000000 in
lemma at_seven : a 7 = 16 := by
  have test : ∀ m ∈ Finset.Icc 1 16,
      (∀ i ∈ Finset.Icc 1 7, ∀ j ∈ Finset.Icc 1 7,
        Nat.totient i * Nat.primeCounting (i ^ 2) % m =
        Nat.totient j * Nat.primeCounting (j ^ 2) % m → i = j) ↔ m = 16 := by
    decide +kernel
  unfold a
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by decide, ?_⟩
    intro i hi j hj
    exact (test 16 (by decide)).mpr rfl i hi j hj
  · intro m hm
    obtain ⟨hpos, hinj⟩ := hm
    by_contra! hlt
    have heq := (test m (Finset.mem_Icc.mpr ⟨hpos, hlt.le⟩)).mp
      (fun _ hi _ hj => hinj hi hj)
    omega

def H1 : Prop :=
  ∀ n m : ℕ, 0 < m →
    (Set.InjOn (fun k : ℕ => Nat.totient k * Nat.primeCounting (k ^ 2) % m)
      (Finset.Icc 1 n : Set ℕ) ↔
    Set.InjOn (fun k : ℕ => (Nat.totient k * Nat.primeCounting (k ^ 2) / 2) %
      (if Even m then m / 2 else m)) (Finset.Icc 1 n : Set ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 7 →
    ∃ d : ℕ, Odd d ∧ d ≤ n ^ 2 ∧
      Set.InjOn (fun k : ℕ => (Nat.totient k * Nat.primeCounting (k ^ 2) / 2) % d)
        (Finset.Icc 1 n : Set ℕ)

def H3 : Prop :=
  ∀ n e : ℕ, 0 < n → n ≠ 7 → 0 < e → Even e → 2 * e ≤ n ^ 2 →
    Set.InjOn (fun k : ℕ => (Nat.totient k * Nat.primeCounting (k ^ 2) / 2) % e)
      (Finset.Icc 1 n : Set ℕ) →
    ∃ d : ℕ, Odd d ∧ d < 2 * e ∧
      Set.InjOn (fun k : ℕ => (Nat.totient k * Nat.primeCounting (k ^ 2) / 2) % d)
        (Finset.Icc 1 n : Set ℕ)

lemma odd_bound (half : H1) (n d : ℕ) (hd : Odd d)
    (hinj : Set.InjOn (fun k : ℕ => (Nat.totient k * Nat.primeCounting (k ^ 2) / 2) % d)
      (Finset.Icc 1 n : Set ℕ)) :
    0 < a n ∧ a n ≤ d := by
  have pos : 0 < d := by obtain ⟨t, ht⟩ := hd; omega
  have hh := half n d pos
  rw [if_neg (Nat.not_even_iff_odd.mpr hd)] at hh
  let S := {m : ℕ | 0 < m ∧
    Set.InjOn (fun k => Nat.totient k * Nat.primeCounting (k ^ 2) % m)
      (Finset.Icc 1 n : Set ℕ)}
  have hdS : d ∈ S := ⟨pos, hh.mpr hinj⟩
  have hS : S.Nonempty := ⟨d, hdS⟩
  exact ⟨(Nat.sInf_mem hS).1, Nat.sInf_le hdS⟩

lemma separating_minimum (n : ℕ) (h : 0 < a n) :
    Set.InjOn (fun k : ℕ => Nat.totient k * Nat.primeCounting (k ^ 2) % a n)
      (Finset.Icc 1 n : Set ℕ) := by
  let S := {m : ℕ | 0 < m ∧
    Set.InjOn (fun k => Nat.totient k * Nat.primeCounting (k ^ 2) % m)
      (Finset.Icc 1 n : Set ℕ)}
  have hn : S.Nonempty := by
    by_contra hempty
    change 0 < sInf S at h
    rw [Set.not_nonempty_iff_eq_empty.mp hempty] at h
    simp at h
  exact (Nat.sInf_mem hn).2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a263321.main := by
  intro half witness improve n hn
  by_cases he : n = 7
  · subst n
    rw [at_seven]
    decide
  obtain ⟨d, hd, hdle, hdinj⟩ := witness n hn he
  obtain ⟨hpos, hle⟩ := odd_bound half n d hd hdinj
  have bound := hle.trans hdle
  refine ⟨bound, ?_, fun h => (he h).elim⟩
  intro ha
  have hsmall := (half n (a n) hpos).mp (separating_minimum n hpos)
  rw [if_pos ha] at hsmall
  have htwice : 2 * (a n / 2) = a n := by obtain ⟨t, ht⟩ := ha; omega
  by_cases hpar : Even (a n / 2)
  · obtain ⟨b, hb, hlt, hbinj⟩ := improve n (a n / 2) hn he (by omega) hpar (by omega) hsmall
    have := (odd_bound half n b hb hbinj).2
    omega
  · have := (odd_bound half n _ (Nat.not_even_iff_odd.mp hpar) hsmall).2
    omega

theorem necessary (half : H1)
    (claim : ∀ n : ℕ, 0 < n → a n ≤ n ^ 2 ∧ (Even (a n) ↔ n = 7)) :
    H2 ∧ H3 := by
  have best (n : ℕ) (hn : 0 < n) (he : n ≠ 7) :
      Odd (a n) ∧ Set.InjOn
        (fun k : ℕ => (Nat.totient k * Nat.primeCounting (k ^ 2) / 2) % a n)
        (Finset.Icc 1 n : Set ℕ) := by
    have hne : ¬ Even (a n) := fun h => he ((claim n hn).2.mp h)
    have ho := Nat.not_even_iff_odd.mp hne
    have hp : 0 < a n := by obtain ⟨t, ht⟩ := ho; omega
    have h := (half n (a n) hp).mp (separating_minimum n hp)
    rw [if_neg hne] at h
    exact ⟨ho, h⟩
  constructor
  · intro n hn he
    exact ⟨a n, (best n hn he).1, (claim n hn).1, (best n hn he).2⟩
  · intro n e hn he hp _ _ hinj
    obtain ⟨ho, hsep⟩ := best n hn he
    refine ⟨a n, ho, ?_, hsep⟩
    have h := half n (2 * e) (by omega)
    rw [if_pos (show Even (2 * e) from ⟨e, by omega⟩), show 2 * e / 2 = e by omega] at h
    have hle : a n ≤ 2 * e := Nat.sInf_le ⟨by omega, h.mpr hinj⟩
    obtain ⟨t, ht⟩ := ho
    omega

end OMA.R_oeis_a263321_R1
