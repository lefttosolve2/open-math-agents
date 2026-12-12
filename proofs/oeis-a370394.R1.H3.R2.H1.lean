import OMAReductions.R_oeis_a370394_R1_H3_R2

-- Step oeis-a370394.R1.H3.R2.H1: hypothesis H1 of reduction oeis-a370394.R1.H3.R2
-- Credit: @ordinarybob

namespace OMA.P_oeis_a370394_R1_H3_R2_H1

open OMA.S_oeis_a370394

private def dropsBelow (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.blt x n
  | k + 1, x => Nat.blt x n || dropsBelow n k (f x)

private lemma dropsBelow_sound (n : ℕ) : ∀ k x, dropsBelow n k x = true →
    ∃ t, f^[t] x < n
  | 0, x, h => ⟨0, by simpa [dropsBelow, Nat.blt_eq] using h⟩
  | k + 1, x, h => by
    simp only [dropsBelow, Bool.or_eq_true, Nat.blt_eq] at h
    rcases h with hlt | hrec
    · exact ⟨0, hlt⟩
    · obtain ⟨t, ht⟩ := dropsBelow_sound n k (f x) hrec
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma small_drops :
    (List.range 666).all (fun k => dropsBelow (54 * k + 45) 35 (54 * k + 45)) = true := by
  decide +kernel

private lemma large_of_no_drop {n : ℕ} (hn : n % 54 = 45) (hno : ∀ t, n ≤ f^[t] n) :
    36000 < n := by
  by_contra! hle
  have hk : n / 54 < 666 := by omega
  have hmem : n / 54 ∈ List.range 666 := List.mem_range.mpr hk
  have hdb := List.all_eq_true.mp small_drops (n / 54) hmem
  have hneq : 54 * (n / 54) + 45 = n := by omega
  rw [hneq] at hdb
  obtain ⟨t, ht⟩ := dropsBelow_sound n 35 n hdb
  exact absurd ht (not_lt.mpr (hno t))

private lemma split_three : ∀ w : ℕ, 0 < w → ∃ a u : ℕ, w = 3 ^ a * u ∧ u % 3 ≠ 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw
    by_cases h3 : w % 3 = 0
    · have hdiv_pos : 0 < w / 3 := by omega
      have hdiv_lt : w / 3 < w := Nat.div_lt_self hw (by decide)
      obtain ⟨a, u, heq, hu⟩ := ih (w / 3) hdiv_lt hdiv_pos
      refine ⟨a + 1, u, ?_, hu⟩
      rw [pow_succ', mul_assoc, ← heq]
      omega
    · exact ⟨0, w, by simp, h3⟩

private lemma odd_pow_odd {b : ℕ} (hb : Odd b) (a : ℕ) : Odd (b ^ a) :=
  hb.pow

private lemma rising_pairs : ∀ a u : ℕ, Odd u → f^[2 * a] (3 ^ a * u + 1) = 5 ^ a * u + 1
  | 0, u, _ => by simp
  | a + 1, u, hu => by
    have h3u : Odd (3 ^ a * u) := (odd_pow_odd ⟨1, rfl⟩ a).mul hu
    have heven : (3 ^ (a + 1) * u + 1) % 2 = 0 := by
      rcases h3u with ⟨k, hk⟩
      have : 3 ^ (a + 1) * u + 1 = 3 * (3 ^ a * u) + 1 := by rw [pow_succ']; ring
      omega
    have hf1 : f (3 ^ (a + 1) * u + 1) = 3 ^ a * u := by
      simp only [f, heven, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have : 3 ^ (a + 1) * u + 1 = 3 * (3 ^ a * u) + 1 := by rw [pow_succ']; ring
      omega
    have hodd1 : (3 ^ a * u) % 2 = 1 := by rcases h3u with ⟨k, hk⟩; omega
    have hf2 : f (3 ^ a * u) = 3 ^ a * (5 * u) + 1 := by
      simp only [f, hodd1, ↓reduceIte]
      ring
    have h5u : Odd (5 * u) := Odd.mul ⟨2, rfl⟩ hu
    have hiter : f^[2 * (a + 1)] (3 ^ (a + 1) * u + 1) =
        f^[2 * a] (f (f (3 ^ (a + 1) * u + 1))) := by
      rw [show 2 * (a + 1) = 2 * a + 2 by omega, Function.iterate_add_apply]
      rfl
    rw [hiter, hf1, hf2, rising_pairs a (5 * u) h5u]
    rw [pow_succ']
    ring

private lemma five_pow_mul_not_dvd_three {a u : ℕ} (hu : u % 3 ≠ 0) : (5 ^ a * u) % 3 ≠ 0 := by
  intro h0
  have hdvd : 3 ∣ 5 ^ a * u := Nat.dvd_of_mod_eq_zero h0
  rcases (by decide : Nat.Prime 3).dvd_mul.mp hdvd with h5 | hu3
  · have h35 : 3 ∣ 5 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h5
    omega
  · exact hu (Nat.mod_eq_zero_of_dvd hu3)

private lemma block_step {n : ℕ} (hn_odd : Odd n) (hno : ∀ t, n ≤ f^[t] n)
    {w : ℕ} (hw_odd : Odd w) (hw_ge : 3 * n ≤ w) (hw_orb : ∃ t, f^[t] n = w + 1) :
    ∃ w' a d : ℕ, Odd w' ∧ 3 * n ≤ w' ∧ (∃ t, f^[t] n = w' + 1) ∧
      (d = 2 ∨ d = 4) ∧ 5 ^ a * w = 3 ^ a * (3 * w' + d) := by
  have hw_pos : 0 < w := by rcases hw_odd with ⟨k, rfl⟩; omega
  obtain ⟨a, u, hwu, hu3⟩ := split_three w hw_pos
  have hu_odd : Odd u := by
    by_contra hnu
    rw [Nat.not_odd_iff_even] at hnu
    exact (Nat.not_even_iff_odd.mpr hw_odd) (hwu ▸ hnu.mul_left (3 ^ a))
  obtain ⟨t, ht⟩ := hw_orb
  have hrise : f^[t + 2 * a] n = 5 ^ a * u + 1 := by
    rw [Nat.add_comm, Function.iterate_add_apply, ht, hwu]
    exact rising_pairs a u hu_odd
  have h5au_odd : Odd (5 ^ a * u) := (odd_pow_odd ⟨2, rfl⟩ a).mul hu_odd
  have h5au_even : (5 ^ a * u + 1) % 2 = 0 := by rcases h5au_odd with ⟨k, hk⟩; omega
  set E' := (5 ^ a * u + 1) / 3
  have hE'_orb : f^[t + 2 * a + 1] n = E' := by
    rw [Function.iterate_succ_apply', hrise]
    simp only [f, h5au_even, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, E']
  have hmod3 := five_pow_mul_not_dvd_three (a := a) hu3
  have hE'_even : E' % 2 = 0 := by
    rcases h5au_odd with ⟨k, hk⟩
    have : (5 ^ a * u) % 3 = 1 ∨ (5 ^ a * u) % 3 = 2 := by omega
    rcases this with h1 | h2 <;> omega
  have hE'_ge : 3 * n + 1 ≤ E' := by
    by_contra! hlt
    have hE'_lt : E' < 3 * n := by
      rcases hn_odd with ⟨k, rfl⟩
      omega
    have hfE' : f E' = E' / 3 := by
      simp only [f, hE'_even, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hdrop : f^[t + 2 * a + 2] n < n := by
      rw [Function.iterate_succ_apply', hE'_orb, hfE']
      omega
    exact absurd hdrop (not_lt.mpr (hno (t + 2 * a + 2)))
  have h12 : (5 ^ a * u) % 3 = 1 ∨ (5 ^ a * u) % 3 = 2 := by omega
  rcases h12 with h1 | h2
  · refine ⟨E' - 1, a, 4, ?_, by omega, ⟨t + 2 * a + 1, by omega⟩, Or.inr rfl, ?_⟩
    · exact ⟨(E' - 2) / 2, by omega⟩
    · have h3E : 3 * (E' - 1) + 4 = 5 ^ a * u := by omega
      rw [h3E, hwu]; ring
  · refine ⟨E' - 1, a, 2, ?_, by omega, ⟨t + 2 * a + 1, by omega⟩, Or.inl rfl, ?_⟩
    · exact ⟨(E' - 2) / 2, by omega⟩
    · have h3E : 3 * (E' - 1) + 2 = 5 ^ a * u := by omega
      rw [h3E, hwu]; ring

end OMA.P_oeis_a370394_R1_H3_R2_H1

theorem OMA.solution : OMA.R_oeis_a370394_R1_H3_R2.H1 := by
  classical
  intro n hn hno
  have hlarge := OMA.P_oeis_a370394_R1_H3_R2_H1.large_of_no_drop hn hno
  have hn_odd : Odd n := ⟨n / 2, by omega⟩
  have hinit : Odd (5 * n) ∧ 3 * n ≤ 5 * n ∧ (∃ t, OMA.S_oeis_a370394.f^[t] n = 5 * n + 1) := by
    refine ⟨Odd.mul ⟨2, rfl⟩ hn_odd, by omega, 1, ?_⟩
    simp only [Function.iterate_one, OMA.S_oeis_a370394.f]
    have : n % 2 = 1 := by omega
    simp [this]
  let P (w : ℕ) : Prop :=
    Odd w ∧ 3 * n ≤ w ∧ (∃ t, OMA.S_oeis_a370394.f^[t] n = w + 1)
  have hstep_ex : ∀ s : {w : ℕ // P w},
      ∃ s' : {w : ℕ // P w}, ∃ a d : ℕ,
        (d = 2 ∨ d = 4) ∧ 5 ^ a * s.1 = 3 ^ a * (3 * s'.1 + d) := by
    intro ⟨w, hwo, hwg, hwb⟩
    obtain ⟨w', a, d, hwo', hwg', hwb', hd, heq⟩ :=
      OMA.P_oeis_a370394_R1_H3_R2_H1.block_step hn_odd hno hwo hwg hwb
    exact ⟨⟨w', hwo', hwg', hwb'⟩, a, d, hd, heq⟩
  let nextS (s : {w : ℕ // P w}) : {w : ℕ // P w} := Classical.choose (hstep_ex s)
  let seq : ℕ → {w : ℕ // P w} := fun i => nextS^[i] ⟨5 * n, hinit⟩
  let w : ℕ → ℕ := fun i => (seq i).1
  let a : ℕ → ℕ := fun i => Classical.choose (Classical.choose_spec (hstep_ex (seq i)))
  let d : ℕ → ℕ := fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep_ex (seq i))))
  refine ⟨hlarge, w, a, d, rfl, fun i => ⟨(seq i).2.1, (seq i).2.2.1⟩, fun i => ?_⟩
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep_ex (seq i))))
  have hseq_succ : seq (i + 1) = nextS (seq i) := Function.iterate_succ_apply' nextS i ⟨5 * n, hinit⟩
  simpa only [w, a, d, hseq_succ] using hspec
