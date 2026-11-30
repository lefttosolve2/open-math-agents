import OMAReductions.R_oeis_a380483_R1

namespace A5A380483

open OMA.S_oeis_a380483

lemma A_eq (m : ℕ) (hm : m ≠ 0) :
    A010846 m = ((Finset.Icc 1 m).filter (fun j => j ∣ m ^ j)).card := by
  unfold A010846
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hj0 : j ≠ 0 := by
    have := (Finset.mem_Icc.mp hj).1
    omega
  exact (Nat.dvd_pow_self_iff hj0 hm).symm

def SA : Finset ℕ :=
  {1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 81, 96, 108, 128, 144, 162,
    192, 216}

def ST : Finset ℕ := {1, 2, 3, 4, 6}

lemma SA_card : SA.card = 26 := by decide

lemma ST_card : ST.card = 5 := by decide

lemma SA_prop : ∀ a ∈ SA, 1 ≤ a ∧ a ≤ 216 ∧ a ∣ 6 ^ a ∧ a ∣ 6 ^ 8 := by decide

lemma ST_prop : ∀ t ∈ ST, 1 ≤ t ∧ t ≤ 6 ∧ t ∣ 6 ^ 2 := by decide

lemma big (p : ℕ) (hp : p.Prime) (h37 : 37 ≤ p) : 31 ≤ A010846 (6 * p) := by
  rw [A_eq _ (by omega)]
  have hB : (ST.image (fun t => t * p)).card = 5 := by
    rw [Finset.card_image_of_injective _
      (fun a b h => Nat.eq_of_mul_eq_mul_right (by omega) h)]
    exact ST_card
  have hdisj : Disjoint SA (ST.image (fun t => t * p)) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxB
    have hdvd : t * p ∣ 6 ^ 8 := (SA_prop _ hxA).2.2.2
    have hp6 : p ∣ 6 ^ 8 := (dvd_mul_left p t).trans hdvd
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hp6)
    omega
  have hsub : SA ∪ ST.image (fun t => t * p) ⊆
      (Finset.Icc 1 (6 * p)).filter (fun j => j ∣ (6 * p) ^ j) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with hxA | hxB
    · obtain ⟨h1, h2, h3, -⟩ := SA_prop x hxA
      exact ⟨⟨h1, by omega⟩, h3.trans (pow_dvd_pow_of_dvd (dvd_mul_right 6 p) x)⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨h1, h2, h3⟩ := ST_prop t ht
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      have h4 : t * p ∣ (6 * p) ^ 2 := by
        rw [mul_pow]
        exact Nat.mul_dvd_mul h3 (dvd_pow_self p (by norm_num))
      exact h4.trans (pow_dvd_pow _ (by nlinarith))
  calc 31 = (SA ∪ ST.image (fun t => t * p)).card := by
        rw [Finset.card_union_of_disjoint hdisj, SA_card, hB]
    _ ≤ _ := Finset.card_le_card hsub

set_option maxRecDepth 100000 in
lemma key (p : ℕ) (hp : p.Prime) : A010846 (6 * p) ≠ 30 := by
  rcases le_or_gt 37 p with h | h
  · have := big p hp h
    omega
  · interval_cases p <;>
      first
      | (norm_num at hp; done)
      | (rw [A_eq _ (by norm_num)]; decide)

end A5A380483

theorem OMA.solution : OMA.R_oeis_a380483_R1.H1 := by
  have hne : ¬ ∃ k : ℕ, 1 ≤ k ∧
      OMA.S_oeis_a380483.A010846 (6 * OMA.S_oeis_a380483.prime k) = 30 := by
    rintro ⟨k, -, hk⟩
    exact A5A380483.key (OMA.S_oeis_a380483.prime k) (Nat.prime_nth_prime (k - 1)) hk
  unfold OMA.R_oeis_a380483_R1.H1 OMA.S_oeis_a380483.a
  rw [dif_neg hne]
