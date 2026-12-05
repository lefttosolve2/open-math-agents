import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R2

open Finset Nat

private lemma coprime_smooth {m n k : ℕ} (hs : m ∈ smoothNumbers (k + 1))
    (hC : ∀ p, p.Prime → p ∣ choose n k → k < p) : Nat.Coprime m (choose n k) := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpC
  have h1 := (mem_smoothNumbers'.1 hs) p hp hpm
  have h2 := hC p hp hpC
  omega

private lemma smooth_term_dvd {n k i : ℕ} (hi : i < k)
    (hC : ∀ p, p.Prime → p ∣ choose n k → k < p)
    (hs : n - i ∈ smoothNumbers (k + 1)) : (n - i) ∣ k ! := by
  have hprod : (n - i) ∣ ∏ t ∈ range k, (n - t) :=
    Finset.dvd_prod_of_mem (fun t => n - t) (mem_range.2 hi)
  rw [← descFactorial_eq_prod_range, descFactorial_eq_factorial_mul_choose] at hprod
  exact (coprime_smooth hs hC).dvd_of_dvd_mul_right hprod

private lemma smooth_witness {n k : ℕ} (hd : Erdos1093.deficiency n k = 1) :
    ∃ i : ℕ, i < k ∧ n - i ∈ smoothNumbers (k + 1) := by
  unfold Erdos1093.deficiency at hd
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hd
  have himem : i ∈ (range k).filter (fun i => n - i ∈ smoothNumbers (k + 1)) := by
    rw [hi]
    exact mem_singleton_self i
  exact ⟨i, mem_range.mp (mem_filter.mp himem).1, (mem_filter.mp himem).2⟩

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_i_R2.H1 := by
  intro k
  refine (Set.finite_Iic (k ! + k)).subset ?_
  rintro n ⟨h2k, hd, hC⟩
  obtain ⟨i, hik, hs⟩ := smooth_witness hd
  have hle : n - i ≤ k ! := Nat.le_of_dvd (Nat.factorial_pos k) (smooth_term_dvd hik hC hs)
  change n ≤ k ! + k
  omega
