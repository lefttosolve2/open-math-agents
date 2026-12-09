import OMAReductions.R_oeis_a360519_R1

/-
Released under the Apache-2.0 license.
Independent proof: fresh semiprime candidates, prefix invariants, and list indexing.
-/

namespace OMA.A360519Aux
open OMA.S_oeis_a360519

lemma inC_ne_zero {m : ℕ} (hm : InC m) : m ≠ 0 := by
  rintro rfl
  simp [InC] at hm

lemma candidate_exists (x y : ℕ) (l : List ℕ) (hy : y ≠ 0)
    (hxy : ¬ x.primeFactors ⊆ y.primeFactors) :
    ∃ m : ℕ, InC m ∧ m ∉ (x :: y :: l) ∧ 1 < Nat.gcd m x ∧
      Nat.Coprime m y ∧ ¬ m.primeFactors ⊆ x.primeFactors := by
  classical
  obtain ⟨p, hpx, hpy⟩ := Finset.not_subset.mp hxy
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpx
  have hpdvd : p ∣ x := Nat.dvd_of_mem_primeFactors hpx
  have hple : p ≤ x := Nat.le_of_mem_primeFactors hpx
  have hx : x ≠ 0 := (Nat.mem_primeFactors.mp hpx).2.2
  have hpn : ¬ p ∣ y := by
    intro h
    exact hpy (hp.mem_primeFactors h hy)
  obtain ⟨q, hqbound, hq⟩ := Nat.exists_infinite_primes (x + y + l.sum + 1)
  have hqx : x < q := by omega
  have hqy : y < q := by omega
  have hpq : p ≠ q := by omega
  have hmpos : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have hpm : p ∈ (p * q).primeFactors := hp.mem_primeFactors (dvd_mul_right p q) hmpos
  have hqm : q ∈ (p * q).primeFactors := hq.mem_primeFactors (dvd_mul_left q p) hmpos
  have hqnx : q ∉ x.primeFactors := by
    intro h
    have := Nat.le_of_mem_primeFactors h
    omega
  have hqny : ¬ q ∣ y := by
    intro h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hy) h
    omega
  have hqle : q ≤ p * q := by
    have := hp.one_lt
    nlinarith
  refine ⟨p * q, Or.inr ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : ({p, q} : Finset ℕ) ⊆ (p * q).primeFactors := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hpm
      · exact hqm
    have := Finset.card_le_card hsub
    simpa [hpq] using this
  · intro h
    have hmle := List.le_sum_of_mem h
    simp only [List.sum_cons] at hmle
    omega
  · have hpgcd : p ∣ Nat.gcd (p * q) x := Nat.dvd_gcd (dvd_mul_right p q) hpdvd
    have hgle : p ≤ Nat.gcd (p * q) x :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (Nat.pos_of_ne_zero hmpos)) hpgcd
    exact lt_of_lt_of_le hp.one_lt hgle
  · exact (hp.coprime_iff_not_dvd.mpr hpn).mul_left (hq.coprime_iff_not_dvd.mpr hqny)
  · intro h
    exact hqnx (h hqm)

lemma next_spec (x y : ℕ) (l : List ℕ) (hy : y ≠ 0)
    (hxy : ¬ x.primeFactors ⊆ y.primeFactors) :
    InC (next (x :: y :: l)) ∧ next (x :: y :: l) ∉ (x :: y :: l) ∧
      1 < Nat.gcd (next (x :: y :: l)) x ∧
      Nat.Coprime (next (x :: y :: l)) y ∧
      ¬ (next (x :: y :: l)).primeFactors ⊆ x.primeFactors := by
  exact csInf_mem (candidate_exists x y l hy hxy)

lemma build_invariant (n : ℕ) :
    (build n).Nodup ∧ (∀ x ∈ build n, InC x) ∧
      ∃ x y l, build n = x :: y :: l ∧ x ≠ 0 ∧ y ≠ 0 ∧
        ¬ x.primeFactors ⊆ y.primeFactors := by
  induction n with
  | zero =>
    refine ⟨by norm_num [build], ?_, 6, 1, [], rfl, by decide, by decide, ?_⟩
    · intro x hx
      simp only [build, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · apply Or.inr
        have hsub : ({2, 3} : Finset ℕ) ⊆ (6 : ℕ).primeFactors := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> norm_num [Nat.mem_primeFactors, Nat.prime_two, Nat.prime_three]
        exact le_trans (by decide : 2 ≤ ({2, 3} : Finset ℕ).card)
          (Finset.card_le_card hsub)
      · exact Or.inl rfl
    · intro h
      have hp : 2 ∈ (6 : ℕ).primeFactors := by norm_num [Nat.mem_primeFactors, Nat.prime_two, Nat.prime_three]
      have := h hp
      simpa using this
  | succ n ih =>
    obtain ⟨hnd, hc, x, y, l, hbuild, hx, hy, hxy⟩ := ih
    have hspec := next_spec x y l hy hxy
    rw [build, hbuild]
    refine ⟨List.nodup_cons.mpr ⟨hspec.2.1, hbuild ▸ hnd⟩, ?_,
      next (x :: y :: l), x, y :: l, rfl, inC_ne_zero hspec.1, hx, hspec.2.2.2.2⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hspec.1
    · exact hc z (by simpa only [hbuild] using hz)

lemma build_nodup (n : ℕ) : (build n).Nodup := (build_invariant n).1

lemma build_inC (n : ℕ) : ∀ x ∈ build n, InC x := (build_invariant n).2.1

end OMA.A360519Aux

namespace OMA.A360519Aux

open OMA.S_oeis_a360519

theorem index_build_length (n : ℕ) : (build n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih, Nat.add_assoc]

theorem build_getD_stable (n m k : ℕ) (h : n ≤ m) (hk : k < n + 2) :
    (build m).reverse.getD k 0 = (build n).reverse.getD k 0 := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
      rw [build, List.reverse_cons, List.getD_append]
      · exact ih
      · simp only [List.length_reverse, index_build_length]
        omega

theorem sequence_injective_of_nodup (hnd : ∀ n : ℕ, (build n).Nodup) :
    OMA.R_oeis_a360519_R1.H2 := by
  intro i j hi hj hij
  have hi' : i - 1 < (build (i + j)).reverse.length := by
    simp only [List.length_reverse, index_build_length]
    omega
  have hj' : j - 1 < (build (i + j)).reverse.length := by
    simp only [List.length_reverse, index_build_length]
    omega
  have hai : a i = (build (i + j)).reverse[i - 1] := by
    unfold a
    rw [← build_getD_stable i (i + j) (i - 1) (by omega) (by omega)]
    exact List.getD_eq_getElem _ _ hi'
  have haj : a j = (build (i + j)).reverse[j - 1] := by
    unfold a
    rw [← build_getD_stable j (i + j) (j - 1) (by omega) (by omega)]
    exact List.getD_eq_getElem _ _ hj'
  have hnd' : (build (i + j)).reverse.Nodup := List.nodup_reverse.mpr (hnd (i + j))
  have hs : i - 1 = j - 1 :=
    hnd'.getElem_inj_iff.mp (hai.symm.trans (hij.trans haj))
  omega

theorem sequence_inC_of_build_inC
    (hc : ∀ n : ℕ, ∀ x ∈ build n, InC x) (n : ℕ) (hn : 1 ≤ n) : InC (a n) := by
  have hlen : n - 1 < (build n).reverse.length := by
    simp only [List.length_reverse, index_build_length]
    omega
  unfold a
  rw [List.getD_eq_getElem _ _ hlen]
  exact hc n _ (List.mem_reverse.mp (List.getElem_mem _))

end OMA.A360519Aux


theorem OMA.solution : OMA.R_oeis_a360519_R1.H2 := by
  exact OMA.A360519Aux.sequence_injective_of_nodup OMA.A360519Aux.build_nodup
