import OMAStatements.S_arxiv_2210_11354

open Finset OMA.S_arxiv_2210_11354

namespace OMA.X_arxiv_2210_11354

lemma s_two (n : ℕ) : 2 ≤ s n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [s]
    have h := Nat.mul_le_mul_left (s n) (show 1 ≤ s n - 1 by omega)
    omega

lemma s_mono : Monotone s := by
  apply monotone_nat_of_le_succ
  intro n
  rw [s]
  have h := Nat.mul_le_mul_left (s n) (show 1 ≤ s n - 1 by have := s_two n; omega)
  omega

lemma s_seven {n : ℕ} (hn : 2 ≤ n) : 7 ≤ s n := s_mono hn

lemma predecessor (n : ℕ) : s (n + 1) - 1 = s n * (s n - 1) := by rw [s, Nat.add_sub_cancel]

lemma divides_predecessor {n i : ℕ} (hi : i < n) : s i ∣ s n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [predecessor]
    by_cases h : i = n
    · exact h ▸ dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

lemma sum_quotients (n : ℕ) :
    ∑ i ∈ range n, (s n - 1) / s i = s n - 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ, predecessor, Nat.mul_comm (s n) (s n - 1)]
    have hdiv : ∀ i ∈ range n,
        ((s n - 1) * s n) / s i = ((s n - 1) / s i) * s n := by
      intro i hi
      rw [Nat.mul_comm (s n - 1) (s n), Nat.mul_div_assoc _ (divides_predecessor (mem_range.mp hi)),
        Nat.mul_comm]
    rw [sum_congr rfl hdiv, ← sum_mul, ih, Nat.mul_div_cancel _ (by have := s_two n; omega), s]
    have hs := s_two n
    have he : s n - 1 = (s n - 2) + 1 := by omega
    rw [he, mul_add, mul_one, mul_comm (s n)]
    omega

lemma s_mod_eight {n : ℕ} (hn : 1 ≤ n) :
    s n % 8 = if Even n then 7 else 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      decide
    · specialize ih (by omega)
      by_cases he : Even n
      · have h₁ : s n % 8 = 7 := by simpa [he] using ih
        have h₂ : (s n - 1) % 8 = 6 := by omega
        rw [s, Nat.add_mod (s n * (s n - 1)) 1, Nat.mul_mod (s n) (s n - 1), h₁, h₂]
        simp [Nat.even_add_one, he]
      · have h₁ : s n % 8 = 3 := by simpa [he] using ih
        have h₂ : (s n - 1) % 8 = 2 := by omega
        rw [s, Nat.add_mod (s n * (s n - 1)) 1, Nat.mul_mod (s n) (s n - 1), h₁, h₂]
        simp [Nat.even_add_one, he]

lemma even_top_data {n : ℕ} (hn : 2 ≤ n) (h : Even n) :
    4 ∣ s n ^ 2 - s n + 2 ∧ Odd (top n) ∧
      (4 : ℤ) * top n = (s n : ℤ) ^ 2 - s n + 2 := by
  have hs := s_seven hn
  have hr : s n % 8 = 7 := by simpa [h] using s_mod_eight (n := n) (by omega)
  have hsq : (s n ^ 2) % 8 = 1 := by
    rw [pow_two, Nat.mul_mod (s n), hr]
  have hle : s n ≤ s n ^ 2 := Nat.le_self_pow (by decide) _
  have hmod : (s n ^ 2 - s n + 2) % 8 = 4 := by omega
  have hdvd : 4 ∣ s n ^ 2 - s n + 2 := by omega
  have hv : 4 * top n = s n ^ 2 - s n + 2 := by
    simpa [top, h] using Nat.mul_div_cancel' hdvd
  refine ⟨hdvd, Nat.odd_iff.mpr (by omega), ?_⟩
  have hv' := congrArg (fun y : ℕ => (y : ℤ)) hv
  simpa [Nat.cast_sub hle] using hv'

lemma odd_top_data {n : ℕ} (hn : 2 ≤ n) (h : ¬ Even n) :
    4 ∣ s n ^ 2 - 3 * s n + 4 ∧ Odd (top n) ∧
      (4 : ℤ) * top n = (s n : ℤ) ^ 2 - 3 * s n + 4 := by
  have hs := s_seven hn
  have hr : s n % 8 = 3 := by simpa [h] using s_mod_eight (n := n) (by omega)
  have hsq : (s n ^ 2) % 8 = 1 := by
    rw [pow_two, Nat.mul_mod (s n), hr]
  have h₃ : (3 * s n) % 8 = 1 := by rw [Nat.mul_mod 3, hr]
  have hle : 3 * s n ≤ s n ^ 2 := by rw [pow_two]; gcongr; omega
  have hmod : (s n ^ 2 - 3 * s n + 4) % 8 = 4 := by omega
  have hdvd : 4 ∣ s n ^ 2 - 3 * s n + 4 := by omega
  have hv : 4 * top n = s n ^ 2 - 3 * s n + 4 := by
    simpa [top, h] using Nat.mul_div_cancel' hdvd
  refine ⟨hdvd, Nat.odd_iff.mpr (by omega), ?_⟩
  have hv' := congrArg (fun y : ℕ => (y : ℤ)) hv
  simpa [Nat.cast_sub hle] using hv'

lemma weight_early {n i : ℕ} (hi : i < n) :
    a n i = ((s n - 1) / s i) * x n := by
  rw [a, if_pos hi, d, mul_comm, Nat.mul_div_assoc _ (divides_predecessor hi), mul_comm]

lemma sum_early (n : ℕ) : ∑ i ∈ range n, a n i = (s n - 2) * x n := by
  rw [sum_congr rfl (fun _ hi => weight_early (mem_range.mp hi)), ← sum_mul, sum_quotients]

lemma weight_middle (n : ℕ) : a n n = an n := by simp [a]

lemma weight_last (n : ℕ) : a n (n + 1) = top n := by simp [a]

lemma degree_gap (n : ℕ) : d n - ∑ i ∈ range n, a n i = x n := by
  have hs := s_two n
  rw [sum_early, d, show s n - 1 = (s n - 2) + 1 by omega, add_mul, one_mul]
  omega

lemma degree_zero {n : ℕ} (hn : 0 < n) : d n = 2 * a n 0 := by
  have h : s 0 ∣ d n := (divides_predecessor hn).trans (dvd_mul_right _ _)
  rw [a, if_pos hn]
  exact (Nat.mul_div_cancel' h).symm

lemma one_of_dvd_four_and_odd {g v : ℕ} (hd : g ∣ 4) (hv : g ∣ v) (hodd : Odd v) : g = 1 := by
  have hc : Nat.Coprime 4 v := (Nat.coprime_two_left.mpr hodd).pow_left 2
  exact Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hd hv)

lemma even_b_data {n : ℕ} (hn : 2 ≤ n) (h : Even n) :
    (2 : ℤ) * ((s n ^ 2 - 2 * s n + 7) / 2 : ℕ) =
      (s n : ℤ)^2 - 2 * s n + 7 := by
  have hs := s_seven hn
  have hr : s n % 8 = 7 := by simpa [h] using s_mod_eight (n := n) (by omega)
  have hsq : (s n ^ 2) % 8 = 1 := by rw [pow_two, Nat.mul_mod (s n), hr]
  have hle : 2 * s n ≤ s n ^ 2 := by rw [pow_two]; gcongr; omega
  have hdiv : 2 ∣ s n ^ 2 - 2 * s n + 7 := by omega
  have he := congrArg (fun y : ℕ => (y : ℤ)) (Nat.mul_div_cancel' hdiv)
  simpa [Nat.cast_sub hle] using he

lemma odd_b_data {n : ℕ} (hn : 2 ≤ n) (h : ¬ Even n) :
    (2 : ℤ) * ((s n ^ 2 - 4 * s n + 11) / 2 : ℕ) =
      (s n : ℤ)^2 - 4 * s n + 11 := by
  have hs := s_seven hn
  have hr : s n % 8 = 3 := by simpa [h] using s_mod_eight (n := n) (by omega)
  have hsq : (s n ^ 2) % 8 = 1 := by rw [pow_two, Nat.mul_mod (s n), hr]
  have hle : 4 * s n ≤ s n ^ 2 := by rw [pow_two]; gcongr; omega
  have hdiv : 2 ∣ s n ^ 2 - 4 * s n + 11 := by omega
  have he := congrArg (fun y : ℕ => (y : ℤ)) (Nat.mul_div_cancel' hdiv)
  simpa [Nat.cast_sub hle] using he

end OMA.X_arxiv_2210_11354

open OMA.X_arxiv_2210_11354

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11354.main := by
  intro n hn
  have hs := s_seven hn
  have ha_one : 1 ≤ s n := by omega
  have ha_two : 2 ≤ s n := by omega
  have hodd : Odd (top n) := by
    by_cases he : Even n
    · exact (even_top_data hn he).2.1
    · exact (odd_top_data hn he).2.1
  have hvpos : 0 < top n := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hanpos : 0 < an n := by unfold an; omega
  have hxpos : 0 < x n := by unfold x; omega
  have haZ : (an n : ℤ) = ((s n : ℤ) - 2) * top n + ((s n : ℤ) - 1) := by
    simp [an, Nat.cast_sub ha_two, Nat.cast_sub ha_one]
  have hxZ : (x n : ℤ) = (s n : ℤ) + ((s n : ℤ) - 1) * top n := by
    push_cast [x]
    rw [haZ]
    ring
  have hdZ : (d n : ℤ) = ((s n : ℤ) - 1) * x n := by
    simp [d, Nat.cast_sub ha_one]
  have hd0 := degree_zero (n := n) (by omega)
  have hsum := sum_early n
  have hsplit : (∑ i ∈ range n, a n i) = a n 0 + ∑ i ∈ Ico 1 n, a n i := by
    rw [sum_range_eq_add_Ico _ (show 1 ≤ n by omega)]
  have hgapZ : (2 : ℤ) * d n = 2 * (↑(∑ i ∈ Ico 1 n, a n i) : ℤ) + ((s n : ℤ) + 1) * x n := by
    have hNat : d n = x n + ∑ i ∈ range n, a n i := by
      rw [sum_early, d, show s n - 1 = (s n - 2) + 1 by omega, add_mul, one_mul, add_comm]
    rw [hsplit] at hNat
    have hZ := congrArg (fun y : ℕ => (y : ℤ)) hNat
    have hd0Z := congrArg (fun y : ℕ => (y : ℤ)) hd0
    push_cast at hZ hd0Z ⊢
    nlinarith
  refine ⟨fun he => (even_top_data hn he).1, fun he => (odd_top_data hn he).1,
    fun i hi => (divides_predecessor hi).trans (dvd_mul_right _ _),
    ?_, ?_, ?_, degree_gap n, ?_, ?_⟩
  · intro i hi
    by_cases hie : i < n
    · rw [weight_early hie]
      apply Nat.mul_pos ?_ hxpos
      apply Nat.div_pos ?_ (by have := s_two i; omega)
      exact Nat.le_of_dvd (by omega) (divides_predecessor hie)
    · by_cases h : i = n
      · simpa [h, weight_middle] using hanpos
      · have : i = n + 1 := by omega
        simpa [this, weight_last] using hvpos
  · intro j hj g hg
    have hxg (h : n ≤ j) : g ∣ x n := by
      have hsumg : g ∣ ∑ i ∈ range n, a n i := dvd_sum fun i hi =>
        hg i (by have := mem_range.mp hi; omega) (by have := mem_range.mp hi; omega)
      have hdg := dvd_mul_of_dvd_right (hg 0 (by omega) (by omega)) 2
      rw [← hd0] at hdg
      exact degree_gap n ▸ Nat.dvd_sub hdg hsumg
    have hg_last (h : j ≠ n + 1) : g ∣ top n := by
      simpa [weight_last] using hg (n + 1) (by omega) h.symm
    have hg_middle (h : j ≠ n) : g ∣ an n := by
      simpa [weight_middle] using hg n (by omega) h.symm
    by_cases h0 : j < n
    · have hgv := hg_last (by omega)
      have hga := hg_middle (by omega)
      have hgvZ : (g : ℤ) ∣ (top n : ℤ) := by exact_mod_cast hgv
      have hgaZ : (g : ℤ) ∣ (an n : ℤ) := by exact_mod_cast hga
      have hgs : (g : ℤ) ∣ (s n : ℤ) - 1 := by
        convert Int.dvd_sub hgaZ (dvd_mul_of_dvd_right hgvZ ((s n : ℤ) - 2)) using 1
        rw [haZ]
        ring
      have hg₂ : (g : ℤ) ∣ 2 := by
        by_cases he : Even n
        · convert Int.dvd_sub (dvd_mul_of_dvd_right hgvZ 4)
            (dvd_mul_of_dvd_left hgs (s n : ℤ)) using 1
          rw [(even_top_data hn he).2.2]
          ring
        · convert Int.dvd_sub (dvd_mul_of_dvd_right hgvZ 4)
            (dvd_mul_of_dvd_left hgs ((s n : ℤ) - 2)) using 1
          rw [(odd_top_data hn he).2.2]
          ring
      exact one_of_dvd_four_and_odd ((by exact_mod_cast hg₂ : g ∣ 2).trans (by decide)) hgv hodd
    · by_cases hj' : j = n
      · have hgv := hg_last (by omega)
        have hgx := hxg (by omega)
        have hgvZ : (g : ℤ) ∣ (top n : ℤ) := by exact_mod_cast hgv
        have hgxZ : (g : ℤ) ∣ (x n : ℤ) := by exact_mod_cast hgx
        have hgs : (g : ℤ) ∣ (s n : ℤ) := by
          convert Int.dvd_sub hgxZ (dvd_mul_of_dvd_right hgvZ ((s n : ℤ) - 1)) using 1
          rw [hxZ]
          ring
        by_cases he : Even n
        · have hg₂ : (g : ℤ) ∣ 2 := by
            convert Int.dvd_sub (dvd_mul_of_dvd_right hgvZ 4)
              (dvd_mul_of_dvd_left hgs ((s n : ℤ) - 1)) using 1
            rw [(even_top_data hn he).2.2]
            ring
          exact one_of_dvd_four_and_odd ((by exact_mod_cast hg₂ : g ∣ 2).trans (by decide)) hgv hodd
        · have hg₄ : (g : ℤ) ∣ 4 := by
            convert Int.dvd_sub (dvd_mul_of_dvd_right hgvZ 4)
              (dvd_mul_of_dvd_left hgs ((s n : ℤ) - 3)) using 1
            rw [(odd_top_data hn he).2.2]
            ring
          exact one_of_dvd_four_and_odd (by exact_mod_cast hg₄) hgv hodd
      · have hga := hg_middle hj'
        have hgx := hxg (by omega)
        have hgaZ : (g : ℤ) ∣ (an n : ℤ) := by exact_mod_cast hga
        have hgxZ : (g : ℤ) ∣ (x n : ℤ) := by exact_mod_cast hgx
        have hgV : (g : ℤ) ∣ (top n : ℤ) + 1 := by
          convert Int.dvd_sub hgxZ hgaZ using 1
          rw [hxZ, haZ]
          ring
        have hgone : (g : ℤ) ∣ 1 := by
          convert Int.dvd_sub hgaZ (dvd_mul_of_dvd_right hgV ((s n : ℤ) - 2)) using 1
          rw [haZ]
          ring
        exact Nat.dvd_one.mp (by exact_mod_cast hgone)
  · rw [weight_middle, weight_last]
    have h : (d n : ℤ) = (s n : ℤ) * (an n : ℤ) + top n := by
      rw [hdZ, haZ, hxZ]
      ring
    exact_mod_cast h
  · intro he
    rw [weight_middle, weight_last]
    let b := (s n ^ 2 - 2 * s n + 7) / 2
    have hmono : (2 : ℤ) * ((an n : ℤ) + (b : ℤ) * top n) = ((s n : ℤ) + 1) * x n := by
      calc
        _ = 2 * (an n : ℤ) + (2 * (b : ℤ)) * top n := by ring
        _ = _ := by
          rw [even_b_data hn he, haZ, hxZ]
          linear_combination (even_top_data hn he).2.2
    have h : (d n : ℤ) = (↑(∑ i ∈ Ico 1 n, a n i) : ℤ) + an n + (b : ℤ) * top n := by
      linarith
    exact_mod_cast h
  · intro he
    rw [weight_middle, weight_last]
    let b := (s n ^ 2 - 4 * s n + 11) / 2
    have hmono : (2 : ℤ) * (2 * (an n : ℤ) + (b : ℤ) * top n) = ((s n : ℤ) + 1) * x n := by
      calc
        _ = 4 * (an n : ℤ) + (2 * (b : ℤ)) * top n := by ring
        _ = _ := by
          rw [odd_b_data hn he, haZ, hxZ]
          linear_combination (odd_top_data hn he).2.2
    have h : (d n : ℤ) = (↑(∑ i ∈ Ico 1 n, a n i) : ℤ) + 2 * (an n : ℤ) + (b : ℤ) * top n := by
      linarith
    exact_mod_cast h
