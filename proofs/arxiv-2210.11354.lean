import OMAStatements.S_arxiv_2210_11354
import Mathlib

open OMA.S_arxiv_2210_11354

theorem OMA.P2210_11354.s_succ (k : ℕ) : s (k + 1) = s k * (s k - 1) + 1 := rfl

theorem OMA.P2210_11354.s_ge (k : ℕ) : 2 ≤ s k := by
  induction k with
  | zero => exact le_of_eq rfl
  | succ k ih =>
    rw [OMA.P2210_11354.s_succ]
    obtain ⟨w, hw⟩ : ∃ w, s k = w + 2 := ⟨s k - 2, by omega⟩
    rw [hw]
    have h1 : w + 2 - 1 = w + 1 := by omega
    rw [h1]
    nlinarith

theorem OMA.P2210_11354.s_ge7 (k : ℕ) : 7 ≤ s (k + 2) := by
  have h := OMA.P2210_11354.s_ge k
  rw [OMA.P2210_11354.s_succ (k + 1), OMA.P2210_11354.s_succ k]
  obtain ⟨w, hw⟩ : ∃ w, s k = w + 2 := ⟨s k - 2, by omega⟩
  rw [hw]
  have h1 : w + 2 - 1 = w + 1 := by omega
  rw [h1, Nat.add_sub_cancel]
  have h2 : 2 ≤ (w + 2) * (w + 1) := by nlinarith
  nlinarith

theorem OMA.P2210_11354.s_prod (k : ℕ) : s k = ∏ i ∈ Finset.range k, s i + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [OMA.P2210_11354.s_succ, Finset.prod_range_succ]
    have h1 : s k - 1 = ∏ i ∈ Finset.range k, s i := by omega
    rw [h1, mul_comm]

theorem OMA.P2210_11354.s_dvd {i k : ℕ} (h : i < k) : s i ∣ s k - 1 := by
  have h1 := OMA.P2210_11354.s_prod k
  have h2 : s k - 1 = ∏ j ∈ Finset.range k, s j := by omega
  rw [h2]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr h)

theorem OMA.P2210_11354.s_sum (k : ℕ) :
    ∑ i ∈ Finset.range k, (s k - 1) / s i = s k - 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := OMA.P2210_11354.s_ge k
    obtain ⟨w, hw⟩ : ∃ w, s k = w + 2 := ⟨s k - 2, by omega⟩
    have e : s (k + 1) - 1 = s k * (s k - 1) := by
      rw [OMA.P2210_11354.s_succ, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, e]
    have h1 : ∀ i ∈ Finset.range k, s k * (s k - 1) / s i = s k * ((s k - 1) / s i) := by
      intro i hi
      exact Nat.mul_div_assoc _ (OMA.P2210_11354.s_dvd (Finset.mem_range.mp hi))
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ih,
      Nat.mul_div_cancel_left _ (by omega : 0 < s k), OMA.P2210_11354.s_succ k, hw]
    have h2 : w + 2 - 2 = w := by omega
    have h3 : w + 2 - 1 = w + 1 := by omega
    rw [h2, h3]
    have h4 : (w + 2) * (w + 1) + 1 = (w + 2) * w + (w + 1) + 2 := by ring
    rw [h4, Nat.add_sub_cancel]

theorem OMA.P2210_11354.s_mod (k : ℕ) : s (k + 1) % 8 = if Even k then 3 else 7 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [OMA.P2210_11354.s_succ (k + 1)]
    by_cases hk : Even k
    · rw [if_pos hk] at ih
      have hk' : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
      rw [if_neg hk']
      obtain ⟨q, hq⟩ : ∃ q, s (k + 1) = 8 * q + 3 := ⟨s (k + 1) / 8, by omega⟩
      rw [hq]
      have h1 : 8 * q + 3 - 1 = 8 * q + 2 := by omega
      rw [h1]
      have h2 : (8 * q + 3) * (8 * q + 2) + 1 = 8 * (8 * q ^ 2 + 5 * q) + 7 := by ring
      rw [h2]; omega
    · rw [if_neg hk] at ih
      have hk' : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      rw [if_pos hk']
      obtain ⟨q, hq⟩ : ∃ q, s (k + 1) = 8 * q + 7 := ⟨s (k + 1) / 8, by omega⟩
      rw [hq]
      have h1 : 8 * q + 7 - 1 = 8 * q + 6 := by omega
      rw [h1]
      have h2 : (8 * q + 7) * (8 * q + 6) + 1 = 8 * (8 * q ^ 2 + 13 * q + 5) + 3 := by ring
      rw [h2]; omega

theorem OMA.P2210_11354.key (n : ℕ) (hn : 1 ≤ n) : ∃ u,
    (Even n ∧ s n = 8 * u + 7 ∧ 4 ∣ s n ^ 2 - s n + 2 ∧
      top n = 16 * u ^ 2 + 26 * u + 11) ∨
    (¬ Even n ∧ s n = 8 * u + 3 ∧ 4 ∣ s n ^ 2 - 3 * s n + 4 ∧
      top n = 16 * u ^ 2 + 6 * u + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hm := OMA.P2210_11354.s_mod k
  by_cases hk : Even k
  · rw [if_pos hk] at hm
    have hk' : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
    obtain ⟨q, hq⟩ : ∃ q, s (k + 1) = 8 * q + 3 := ⟨s (k + 1) / 8, by omega⟩
    have h1 : (8 * q + 3) ^ 2 = 64 * q ^ 2 + 24 * q + 3 * (8 * q + 3) := by ring
    have h2 : s (k + 1) ^ 2 - 3 * s (k + 1) + 4 = 4 * (16 * q ^ 2 + 6 * q + 1) := by
      rw [hq, h1, Nat.add_sub_cancel]; ring
    refine ⟨q, Or.inr ⟨hk', hq, Dvd.intro _ h2.symm, ?_⟩⟩
    rw [top, if_neg hk', h2, Nat.mul_div_cancel_left _ (by norm_num)]
  · rw [if_neg hk] at hm
    have hk' : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
    obtain ⟨q, hq⟩ : ∃ q, s (k + 1) = 8 * q + 7 := ⟨s (k + 1) / 8, by omega⟩
    have h1 : (8 * q + 7) ^ 2 = 64 * q ^ 2 + 104 * q + 42 + (8 * q + 7) := by ring
    have h2 : s (k + 1) ^ 2 - s (k + 1) + 2 = 4 * (16 * q ^ 2 + 26 * q + 11) := by
      rw [hq, h1, Nat.add_sub_cancel]; ring
    refine ⟨q, Or.inl ⟨hk', hq, Dvd.intro _ h2.symm, ?_⟩⟩
    rw [top, if_pos hk', h2, Nat.mul_div_cancel_left _ (by norm_num)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11354.main := by
  intro n hn
  obtain ⟨u, hkey⟩ := OMA.P2210_11354.key n (by omega)
  have h7 : 7 ≤ s n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact OMA.P2210_11354.s_ge7 k
  obtain ⟨Q, hS⟩ : ∃ Q, s n = Q + 2 := ⟨s n - 2, by omega⟩
  have hsum : ∑ i ∈ Finset.range n, (Q + 1) / s i = Q := by
    have h := OMA.P2210_11354.s_sum n
    rw [hS] at h
    exact h
  have hdv : ∀ i < n, s i ∣ Q + 1 := by
    intro i hi
    have h := OMA.P2210_11354.s_dvd hi
    rw [hS] at h
    exact h
  have han : an n = Q * top n + (Q + 1) := by
    rw [an, hS]; rfl
  have hx : x n = Q + 2 + (Q + 1) * top n := by
    rw [x, han]; ring
  have hd : d n = (Q + 1) * x n := by
    rw [d, hS]; rfl
  have hai : ∀ i < n, a n i = (Q + 1) / s i * x n := by
    intro i hi
    rw [a, if_pos hi, hd, Nat.mul_comm, Nat.mul_div_assoc _ (hdv i hi), Nat.mul_comm]
  have hann : a n n = an n := by simp [a]
  have hatop : a n (n + 1) = top n := by simp [a]
  have hsumA : ∑ i ∈ Finset.range n, a n i = Q * x n := by
    rw [Finset.sum_congr rfl (fun i hi => hai i (Finset.mem_range.mp hi)), ← Finset.sum_mul,
      hsum]
  have hs0 : s 0 = 2 := rfl
  have ha0 : 2 * a n 0 = (Q + 1) * x n := by
    have h2 : 2 ∣ Q + 1 := by
      have h := hdv 0 (by omega)
      rwa [hs0] at h
    rw [hai 0 (by omega), hs0, ← Nat.mul_assoc, Nat.mul_div_cancel' h2]
  have hIco : a n 0 + ∑ i ∈ Finset.Ico 1 n, a n i = Q * x n := by
    have h := Finset.sum_eq_sum_Ico_succ_bot (show 0 < n by omega) (fun i => a n i)
    rw [← hsumA, Finset.range_eq_Ico]
    exact h.symm
  have hABC : (∃ m, top n = 2 * m + 1) ∧ (∀ g, g ∣ top n → g ∣ Q + 2 → g ∣ 4) ∧
      (∀ g, g ∣ top n → g ∣ Q + 1 → g ∣ 2) := by
    rcases hkey with ⟨_, hu, _, hT⟩ | ⟨_, hu, _, hT⟩
    · have hQ : Q = 8 * u + 5 := by omega
      rw [hT, hQ]
      refine ⟨⟨8 * u ^ 2 + 13 * u + 5, by ring⟩, ?_, ?_⟩
      · intro g h1 h2
        have e : 4 * (16 * u ^ 2 + 26 * u + 11) = (8 * u + 5 + 2) * (8 * u + 6) + 2 := by ring
        have h4 : g ∣ (8 * u + 5 + 2) * (8 * u + 6) + 2 := by
          rw [← e]; exact h1.mul_left 4
        exact ((Nat.dvd_add_right (h2.mul_right _)).mp h4).trans (by norm_num)
      · intro g h1 h2
        have e : 4 * (16 * u ^ 2 + 26 * u + 11) = (8 * u + 5 + 1) * (8 * u + 7) + 2 := by ring
        have h4 : g ∣ (8 * u + 5 + 1) * (8 * u + 7) + 2 := by
          rw [← e]; exact h1.mul_left 4
        exact (Nat.dvd_add_right (h2.mul_right _)).mp h4
    · have hQ : Q = 8 * u + 1 := by omega
      rw [hT, hQ]
      refine ⟨⟨8 * u ^ 2 + 3 * u, by ring⟩, ?_, ?_⟩
      · intro g h1 h2
        have e : 4 * (16 * u ^ 2 + 6 * u + 1) = (8 * u + 1 + 2) * (8 * u) + 4 := by ring
        have h4 : g ∣ (8 * u + 1 + 2) * (8 * u) + 4 := by
          rw [← e]; exact h1.mul_left 4
        exact (Nat.dvd_add_right (h2.mul_right _)).mp h4
      · intro g h1 h2
        have e : 4 * (16 * u ^ 2 + 6 * u + 1) = (8 * u + 1 + 1) * (8 * u + 1) + 2 := by ring
        have h4 : g ∣ (8 * u + 1 + 1) * (8 * u + 1) + 2 := by
          rw [← e]; exact h1.mul_left 4
        exact (Nat.dvd_add_right (h2.mul_right _)).mp h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- clause 1
    intro he
    rcases hkey with ⟨_, _, h, _⟩ | ⟨hne, _, _, _⟩
    · exact h
    · exact absurd he hne
  · -- clause 2
    intro hne
    rcases hkey with ⟨he, _, _, _⟩ | ⟨_, _, h, _⟩
    · exact absurd he hne
    · exact h
  · -- clause 3
    intro i hi
    rw [hd]
    exact (hdv i hi).mul_right _
  · -- clause 4
    intro i hi
    obtain ⟨⟨m, htm⟩, -, -⟩ := hABC
    rcases Nat.lt_or_ge i n with h1 | h1
    · rw [hai i h1]
      have hsi := OMA.P2210_11354.s_ge i
      have hq : 0 < (Q + 1) / s i :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (hdv i h1)) (by omega)
      have hxp : 0 < x n := by rw [hx]; omega
      exact Nat.mul_pos hq hxp
    · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · rw [← h2, hann, han]; omega
      · have h3 : i = n + 1 := by omega
        rw [h3, hatop, htm]; omega
  · -- clause 5
    intro j hj g hg
    obtain ⟨⟨m, htm⟩, hg1, hg2⟩ := hABC
    have fin : g ∣ top n → g ∣ 4 → g = 1 := by
      intro h1 h2
      have hpos : 0 < g := Nat.pos_of_dvd_of_pos h2 (by norm_num)
      have hle : g ≤ 4 := Nat.le_of_dvd (by norm_num) h2
      rw [htm] at h1
      interval_cases g <;> omega
    by_cases hjn : j < n
    · have h1 : g ∣ Q * top n + (Q + 1) := by
        have h := hg n (by omega) (by omega)
        rwa [hann, han] at h
      have h2 : g ∣ top n := by
        have h := hg (n + 1) le_rfl (by omega)
        rwa [hatop] at h
      have h3 : g ∣ Q + 1 := (Nat.dvd_add_right (h2.mul_left Q)).mp h1
      exact fin h2 ((hg2 g h2 h3).trans (by norm_num))
    · have hgx : g ∣ x n := by
        have h1 : g ∣ Q * x n := by
          rw [← hsumA]
          refine Finset.dvd_sum (fun i hi => ?_)
          have hi' := Finset.mem_range.mp hi
          exact hg i (by omega) (by omega)
        have h2 : g ∣ Q * x n + x n := by
          have e : Q * x n + x n = 2 * a n 0 := by rw [ha0]; ring
          rw [e]
          exact (hg 0 (by omega) (by omega)).mul_left 2
        exact (Nat.dvd_add_right h1).mp h2
      rcases Nat.lt_or_ge j (n + 1) with hlt | hge
      · have h2 : g ∣ top n := by
          have h := hg (n + 1) le_rfl (by omega)
          rwa [hatop] at h
        rw [hx] at hgx
        have h3 : g ∣ Q + 2 := (Nat.dvd_add_left (h2.mul_left (Q + 1))).mp hgx
        exact fin h2 (hg1 g h2 h3)
      · have h1 : g ∣ an n := by
          have h := hg n (by omega) (by omega)
          rwa [hann] at h
        have h2 : g ∣ top n + 1 := by
          have e : x n = an n + (top n + 1) := by rw [x]; ring
          rw [e] at hgx
          exact (Nat.dvd_add_right h1).mp hgx
        have h3 : g ∣ 1 := by
          have e : an n = Q * (top n + 1) + 1 := by rw [han]; ring
          rw [e] at h1
          exact (Nat.dvd_add_right (h2.mul_left Q)).mp h1
        exact Nat.dvd_one.mp h3
  · -- clause 6
    rw [hann, hatop, hd, hx, han, hS]; ring
  · -- clause 7
    rw [hsumA, hd]
    have e : (Q + 1) * x n = Q * x n + x n := by ring
    rw [e, Nat.add_sub_cancel_left]
  · -- clause 8
    intro he
    rcases hkey with ⟨_, hu, _, hT⟩ | ⟨hne, _, _, _⟩
    · have hQ : Q = 8 * u + 5 := by omega
      have h0 : a n 0 = (4 * u + 3) * x n := by
        have e : 2 * a n 0 = 2 * ((4 * u + 3) * x n) := by rw [ha0, hQ]; ring
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
      have hI : ∑ i ∈ Finset.Ico 1 n, a n i = (4 * u + 2) * x n := by
        have e : (4 * u + 3) * x n + ∑ i ∈ Finset.Ico 1 n, a n i =
            (4 * u + 3) * x n + (4 * u + 2) * x n := by
          rw [← h0, hIco, hQ, h0]; ring
        exact Nat.add_left_cancel e
      have e1 : (8 * u + 7) ^ 2 = 64 * u ^ 2 + 96 * u + 35 + 2 * (8 * u + 7) := by ring
      have hb : (s n ^ 2 - 2 * s n + 7) / 2 = 32 * u ^ 2 + 48 * u + 21 := by
        rw [hu, e1, Nat.add_sub_cancel]
        have e2 : 64 * u ^ 2 + 96 * u + 35 + 7 = 2 * (32 * u ^ 2 + 48 * u + 21) := by ring
        rw [e2, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hb, hI, hann, hatop, hd, hx, han, hT, hQ]; ring
    · exact absurd he hne
  · -- clause 9
    intro hne
    rcases hkey with ⟨he, _, _, _⟩ | ⟨_, hu, _, hT⟩
    · exact absurd he hne
    · have hQ : Q = 8 * u + 1 := by omega
      have hu1 : 1 ≤ u := by omega
      have h0 : a n 0 = (4 * u + 1) * x n := by
        have e : 2 * a n 0 = 2 * ((4 * u + 1) * x n) := by rw [ha0, hQ]; ring
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
      have hI : ∑ i ∈ Finset.Ico 1 n, a n i = (4 * u) * x n := by
        have e : (4 * u + 1) * x n + ∑ i ∈ Finset.Ico 1 n, a n i =
            (4 * u + 1) * x n + (4 * u) * x n := by
          rw [← h0, hIco, hQ, h0]; ring
        exact Nat.add_left_cancel e
      obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
      have e1 : (8 * (v + 1) + 3) ^ 2 =
          64 * v ^ 2 + 144 * v + 77 + 4 * (8 * (v + 1) + 3) := by ring
      have hb : (s n ^ 2 - 4 * s n + 11) / 2 = 32 * (v + 1) ^ 2 + 8 * (v + 1) + 4 := by
        rw [hu, e1, Nat.add_sub_cancel]
        have e2 : 64 * v ^ 2 + 144 * v + 77 + 11 = 2 * (32 * (v + 1) ^ 2 + 8 * (v + 1) + 4) := by
          ring
        rw [e2, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hb, hI, hann, hatop, hd, hx, han, hT, hQ]; ring
