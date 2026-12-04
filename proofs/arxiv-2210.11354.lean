import OMAStatements.S_arxiv_2210_11354

open OMA.S_arxiv_2210_11354

private lemma s_ge_two : ∀ n : ℕ, 2 ≤ s n
  | 0 => le_rfl
  | n + 1 => by
    have h := s_ge_two n
    change 2 ≤ s n * (s n - 1) + 1
    have h1 : 1 ≤ s n - 1 := by omega
    nlinarith

private lemma s_ge_seven {n : ℕ} (hn : 2 ≤ n) : 7 ≤ s n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have h := ih hk
      change 7 ≤ s k * (s k - 1) + 1
      have h1 : 6 ≤ s k - 1 := by omega
      nlinarith
    · have hk1 : k = 1 := by omega
      subst hk1
      decide

private lemma s_mod_eight : ∀ n : ℕ, 1 ≤ n → s n % 8 = if Even n then 7 else 3 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · have h := ih hk
      change (s k * (s k - 1) + 1) % 8 = if Even (k + 1) then 7 else 3
      have hge := s_ge_two k
      set q := s k / 8
      by_cases he : Even k
      · rw [if_pos he] at h
        have hne : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
        rw [if_neg hne]
        have hsk : s k = 8 * q + 7 := by omega
        have hstep : s k * (s k - 1) + 1 = 8 * (8 * q ^ 2 + 13 * q + 5) + 3 := by
          have hsub : s k - 1 = 8 * q + 6 := by omega
          rw [hsub, hsk]; ring
        rw [hstep]; omega
      · rw [if_neg he] at h
        have he1 : Even (k + 1) := by rw [Nat.even_add_one]; exact he
        rw [if_pos he1]
        have hsk : s k = 8 * q + 3 := by omega
        have hstep : s k * (s k - 1) + 1 = 8 * (8 * q ^ 2 + 5 * q) + 7 := by
          have hsub : s k - 1 = 8 * q + 2 := by omega
          rw [hsub, hsk]; ring
        rw [hstep]; omega
    · have hk0 : k = 0 := by omega
      subst hk0
      decide

private lemma s_sub_one_eq_prod :
    ∀ n : ℕ, s n - 1 = ∏ i ∈ Finset.range n, s i
  | 0 => rfl
  | n + 1 => by
    rw [Finset.prod_range_succ, ← s_sub_one_eq_prod n]
    change s n * (s n - 1) + 1 - 1 = (s n - 1) * s n
    rw [Nat.add_sub_cancel, mul_comm]

private lemma s_dvd_sub_one {n i : ℕ} (hi : i < n) : s i ∣ s n - 1 := by
  rw [s_sub_one_eq_prod n]
  exact Finset.dvd_prod_of_mem s (Finset.mem_range.mpr hi)

private lemma sum_s_div :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (s n - 1) / s i = s n - 2
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have hge : 2 ≤ s n := s_ge_two n
    have hstep : s (n + 1) - 1 = s n * (s n - 1) := by
      change s n * (s n - 1) + 1 - 1 = s n * (s n - 1)
      exact Nat.add_sub_cancel _ 1
    have hlast : (s (n + 1) - 1) / s n = s n - 1 := by
      rw [hstep]
      exact Nat.mul_div_cancel_left (s n - 1) (by omega)
    have hprev :
        ∑ i ∈ Finset.range n, (s (n + 1) - 1) / s i =
          s n * ∑ i ∈ Finset.range n, (s n - 1) / s i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hstep]
      exact Nat.mul_div_assoc (s n) (s_dvd_sub_one (Finset.mem_range.mp hi))
    rw [hprev, hlast, sum_s_div n]
    have hmul : s n * (s n - 2) + s n = s n * (s n - 1) := by
      have h1 : s n - 2 + 1 = s n - 1 := by omega
      calc
        s n * (s n - 2) + s n = s n * (s n - 2 + 1) := by ring
        _ = s n * (s n - 1) := by rw [h1]
    have hge2 : 1 ≤ s (n + 1) - 1 := by rw [hstep]; nlinarith
    omega

private lemma odd_of_dvd_odd {g T : ℕ} (hT : T % 2 = 1) (hdvd : g ∣ T) : g % 2 = 1 := by
  obtain ⟨k, hk⟩ := hdvd
  have hmod := congrArg (· % 2) hk
  rw [hT, Nat.mul_mod] at hmod
  have hgm : g % 2 = 0 ∨ g % 2 = 1 := by omega
  rcases hgm with hg0 | hg1
  · rw [hg0] at hmod; simp at hmod
  · exact hg1

private lemma even_deg_alg (S T : ℕ) (hS : 7 ≤ S) (h4T : 4 * T = S ^ 2 - S + 2) :
    3 * ((S - 1) * (S + (S - 1) * T)) =
      2 * ((S - 2) * (S + (S - 1) * T)) + 2 * ((S - 2) * T + (S - 1)) +
        (S ^ 2 - 2 * S + 7) * T := by
  have hsq1 : S ≤ S ^ 2 := by nlinarith
  have hsq2 : 2 * S ≤ S ^ 2 := by nlinarith
  zify [hsq1, hsq2, show 1 ≤ S by omega, show 2 ≤ S by omega] at h4T ⊢
  linear_combination -h4T

private lemma odd_deg_alg (S T : ℕ) (hS : 7 ≤ S) (h4T : 4 * T = S ^ 2 - 3 * S + 4) :
    3 * ((S - 1) * (S + (S - 1) * T)) =
      2 * ((S - 2) * (S + (S - 1) * T)) + 4 * ((S - 2) * T + (S - 1)) +
        (S ^ 2 - 4 * S + 11) * T := by
  have hsq1 : 3 * S ≤ S ^ 2 := by nlinarith
  have hsq2 : 4 * S ≤ S ^ 2 := by nlinarith
  zify [hsq1, hsq2, show 1 ≤ S by omega, show 2 ≤ S by omega] at h4T ⊢
  linear_combination -h4T

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11354.main := by
  intro n hn
  set S : ℕ := s n
  have hS7 : 7 ≤ S := s_ge_seven hn
  have hmod8 : S % 8 = if Even n then 7 else 3 := s_mod_eight n (by omega)
  have hmod4 : S % 4 = 3 := by
    by_cases he : Even n
    · rw [if_pos he] at hmod8; omega
    · rw [if_neg he] at hmod8; omega
  have h4_even : Even n → 4 ∣ S ^ 2 - S + 2 := by
    intro _
    set q := S / 4
    have hq : S = 4 * q + 3 := by omega
    have hsq : S ≤ S ^ 2 := by nlinarith only [hS7]
    have hsub : S ^ 2 - S + 2 = 4 * (4 * q ^ 2 + 5 * q + 2) := by
      zify [hsq]; rw [hq]; push_cast; ring
    exact ⟨_, hsub⟩
  have h4_odd : ¬ Even n → 4 ∣ S ^ 2 - 3 * S + 4 := by
    intro _
    set q := S / 4
    have hq : S = 4 * q + 3 := by omega
    have hsq : 3 * S ≤ S ^ 2 := by nlinarith only [hS7]
    have hsub : S ^ 2 - 3 * S + 4 = 4 * (4 * q ^ 2 + 3 * q + 1) := by
      zify [hsq]; rw [hq]; push_cast; ring
    exact ⟨_, hsub⟩
  set T : ℕ := top n
  have h4T : 4 * T = if Even n then S ^ 2 - S + 2 else S ^ 2 - 3 * S + 4 := by
    dsimp only [T, top]
    split_ifs with he
    · exact Nat.mul_div_cancel' (h4_even he)
    · exact Nat.mul_div_cancel' (h4_odd he)
  have hT_odd : T % 2 = 1 := by
    set q := S / 8
    by_cases he : Even n
    · rw [if_pos he] at hmod8 h4T
      have hq : S = 8 * q + 7 := by omega
      have hsq : S ≤ S ^ 2 := by nlinarith only [hS7]
      have h4eq : 4 * T = 4 * (16 * q ^ 2 + 26 * q + 11) := by
        rw [h4T]; zify [hsq]; rw [hq]; push_cast; ring
      omega
    · rw [if_neg he] at hmod8 h4T
      have hq : S = 8 * q + 3 := by omega
      have hsq : 3 * S ≤ S ^ 2 := by nlinarith only [hS7]
      have h4eq : 4 * T = 4 * (16 * q ^ 2 + 6 * q + 1) := by
        rw [h4T]; zify [hsq]; rw [hq]; push_cast; ring
      omega
  have hT_pos : 0 < T := by omega
  have han_def : an n = (S - 2) * T + (S - 1) := rfl
  have han_pos : 0 < an n := by
    have h1 : 1 ≤ S - 1 := by omega
    omega
  have hx_eq : x n = S + (S - 1) * T := by
    have h1 : x n = 1 + an n + T := rfl
    rw [h1, han_def]
    zify [show 1 ≤ S by omega, show 2 ≤ S by omega]
    ring
  have hx_pos : 0 < x n := by rw [hx_eq]; omega
  have hd_def : d n = (S - 1) * x n := rfl
  have hd_dvd : ∀ i < n, s i ∣ d n := fun i hi =>
    dvd_mul_of_dvd_left (s_dvd_sub_one hi) (x n)
  have ha_pos : ∀ i ≤ n + 1, 0 < a n i := by
    intro i _
    dsimp only [a]
    split_ifs with hi1 hi2
    · have hdiv_pos : 0 < (S - 1) / s i := by
        have hdvd := s_dvd_sub_one hi1
        have hs_pos : 0 < s i := by have := s_ge_two i; omega
        have hle : s i ≤ S - 1 := Nat.le_of_dvd (by omega) hdvd
        exact Nat.div_pos hle hs_pos
      have ha_eq : d n / s i = (S - 1) / s i * x n := by
        rw [hd_def, mul_comm (S - 1), Nat.mul_div_assoc (x n) (s_dvd_sub_one hi1), mul_comm]
      rw [ha_eq]
      exact Nat.mul_pos hdiv_pos hx_pos
    · exact han_pos
    · exact hT_pos
  have ha_n : a n n = an n := by dsimp only [a]; rw [if_neg (by omega), if_pos rfl]
  have ha_np1 : a n (n + 1) = T := by
    dsimp only [a, T]; rw [if_neg (by omega), if_neg (by omega)]
  have hd_eq : d n = S * a n n + a n (n + 1) := by
    rw [ha_n, ha_np1, hd_def, hx_eq, han_def]
    zify [show 1 ≤ S by omega, show 2 ≤ S by omega]
    ring
  have hsum_range : ∑ i ∈ Finset.range n, a n i = (S - 2) * x n := by
    have h1 : ∑ i ∈ Finset.range n, a n i =
        (∑ i ∈ Finset.range n, (S - 1) / s i) * x n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < n := Finset.mem_range.mp hi
      dsimp only [a]
      rw [if_pos hilt, hd_def, mul_comm (S - 1), Nat.mul_div_assoc (x n) (s_dvd_sub_one hilt), mul_comm]
    rw [h1, sum_s_div n]
  have hd_sub_sum : d n - ∑ i ∈ Finset.range n, a n i = x n := by
    rw [hsum_range, hd_def]
    have hsub : (S - 1) * x n = (S - 2) * x n + x n := by
      zify [show 1 ≤ S by omega, show 2 ≤ S by omega]; ring
    omega
  have ha0 : 2 * a n 0 = d n := by
    dsimp only [a]
    rw [if_pos (by omega)]
    exact Nat.mul_div_cancel' (hd_dvd 0 (by omega))
  have hgcd_an_T : ∀ g : ℕ, g ∣ an n → g ∣ T → g = 1 := by
    intro g hgan hgT
    have hg_Sm1 : g ∣ S - 1 := by
      have h1 : an n - (S - 2) * T = S - 1 := by rw [han_def]; omega
      rw [← h1]
      exact Nat.dvd_sub hgan (dvd_mul_of_dvd_right hgT _)
    have hg_2 : g ∣ 2 := by
      by_cases he : Even n
      · rw [if_pos he] at h4T
        have hsq : S ≤ S ^ 2 := by nlinarith only [hS7]
        have hadd : S * (S - 1) + 2 = 4 * T := by
          rw [h4T]; zify [hsq, show 1 ≤ S by omega]; ring
        have hdecomp : 4 * T - S * (S - 1) = 2 := by omega
        rw [← hdecomp]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right hgT 4) (dvd_mul_of_dvd_right hg_Sm1 S)
      · rw [if_neg he] at h4T
        have hsq : 3 * S ≤ S ^ 2 := by nlinarith only [hS7]
        have hadd : (S - 2) * (S - 1) + 2 = 4 * T := by
          rw [h4T]; zify [hsq, show 1 ≤ S by omega, show 2 ≤ S by omega]; ring
        have hdecomp : 4 * T - (S - 2) * (S - 1) = 2 := by omega
        rw [← hdecomp]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right hgT 4) (dvd_mul_of_dvd_right hg_Sm1 (S - 2))
    have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by omega) hg_2
    have hg_ne0 : g ≠ 0 := by intro h0; subst h0; simp at hg_2
    have hg_odd : g % 2 = 1 := odd_of_dvd_odd hT_odd hgT
    omega
  have hwell : ∀ j ≤ n + 1, ∀ g : ℕ, (∀ i ≤ n + 1, i ≠ j → g ∣ a n i) → g = 1 := by
    intro j hj g hg
    by_cases hjn : j < n
    · exact hgcd_an_T g (by rw [← ha_n]; exact hg n (by omega) (by omega))
        (by rw [← ha_np1]; exact hg (n + 1) (by omega) (by omega))
    · have hg_range : ∀ i < n, g ∣ a n i := fun i hi => hg i (by omega) (by omega)
      have hg_d : g ∣ d n := by
        rw [← ha0]
        exact dvd_mul_of_dvd_right (hg_range 0 (by omega)) 2
      have hg_sum : g ∣ ∑ i ∈ Finset.range n, a n i :=
        Finset.dvd_sum fun i hi => hg_range i (Finset.mem_range.mp hi)
      have hg_x : g ∣ x n := by
        rw [← hd_sub_sum]
        exact Nat.dvd_sub hg_d hg_sum
      by_cases hj_eq : j = n
      · have hgT : g ∣ T := by rw [← ha_np1]; exact hg (n + 1) (by omega) (by omega)
        have hgS : g ∣ S := by
          have h1 : x n - (S - 1) * T = S := by rw [hx_eq]; omega
          rw [← h1]
          exact Nat.dvd_sub hg_x (dvd_mul_of_dvd_right hgT _)
        have hg_4 : g ∣ 4 := by
          by_cases he : Even n
          · rw [if_pos he] at h4T
            have hsq : S ≤ S ^ 2 := by nlinarith only [hS7]
            have hadd : S * (S - 1) + 2 = 4 * T := by
              rw [h4T]; zify [hsq, show 1 ≤ S by omega]; ring
            have hdecomp : 4 * T - S * (S - 1) = 2 := by omega
            have hg2 : g ∣ 2 := by
              rw [← hdecomp]
              exact Nat.dvd_sub (dvd_mul_of_dvd_right hgT 4) (dvd_mul_of_dvd_left hgS _)
            exact hg2.trans (by decide : 2 ∣ 4)
          · rw [if_neg he] at h4T
            have hsq : 3 * S ≤ S ^ 2 := by nlinarith only [hS7]
            have hadd : S * (S - 3) + 4 = 4 * T := by
              rw [h4T]; zify [hsq, show 3 ≤ S by omega]; ring
            have hdecomp : 4 * T - S * (S - 3) = 4 := by omega
            rw [← hdecomp]
            exact Nat.dvd_sub (dvd_mul_of_dvd_right hgT 4) (dvd_mul_of_dvd_left hgS _)
        have hg_odd : g % 2 = 1 := odd_of_dvd_odd hT_odd hgT
        have hg_le4 : g ≤ 4 := Nat.le_of_dvd (by omega) hg_4
        have hg_ne3 : g ≠ 3 := by
          intro h3; subst h3; norm_num at hg_4
        omega
      · have hgan : g ∣ an n := by rw [← ha_n]; exact hg n (by omega) (by omega)
        have hgT : g ∣ T := by
          have h1 : d n - S * an n = T := by rw [hd_eq, ha_n, ha_np1]; omega
          rw [← h1]
          exact Nat.dvd_sub hg_d (dvd_mul_of_dvd_right hgan _)
        exact hgcd_an_T g hgan hgT
  have hsum_ico : a n 0 + ∑ i ∈ Finset.Ico 1 n, a n i = ∑ i ∈ Finset.range n, a n i := by
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
  have hsum_ico2 : d n + 2 * ∑ i ∈ Finset.Ico 1 n, a n i = 2 * ((S - 2) * x n) := by
    have := hsum_ico
    rw [hsum_range] at this
    omega
  have heven_deg : Even n → d n = ∑ i ∈ Finset.Ico 1 n, a n i + a n n +
      (S ^ 2 - 2 * S + 7) / 2 * a n (n + 1) := by
    intro he
    rw [ha_n, ha_np1]
    rw [if_pos he] at h4T
    have hsq2 : 2 * S ≤ S ^ 2 := by nlinarith only [hS7]
    have h2dvd : 2 ∣ S ^ 2 - 2 * S + 7 := by
      set q := S / 2
      have hq : S = 2 * q + 1 := by omega
      have hsub : S ^ 2 - 2 * S + 7 = 2 * (2 * q ^ 2 + 3) := by
        zify [hsq2]; rw [hq]; push_cast; ring
      exact ⟨_, hsub⟩
    have h2b : 2 * ((S ^ 2 - 2 * S + 7) / 2) = S ^ 2 - 2 * S + 7 :=
      Nat.mul_div_cancel' h2dvd
    have h3d : 3 * d n = 2 * ((S - 2) * x n) + 2 * an n + (S ^ 2 - 2 * S + 7) * T := by
      rw [hd_def, hx_eq, han_def]
      exact even_deg_alg S T hS7 h4T
    have h2rhs : 2 * (∑ i ∈ Finset.Ico 1 n, a n i + an n + (S ^ 2 - 2 * S + 7) / 2 * T) =
        2 * ∑ i ∈ Finset.Ico 1 n, a n i + 2 * an n + (S ^ 2 - 2 * S + 7) * T := by
      calc
        2 * (∑ i ∈ Finset.Ico 1 n, a n i + an n + (S ^ 2 - 2 * S + 7) / 2 * T)
            = 2 * ∑ i ∈ Finset.Ico 1 n, a n i + 2 * an n +
                (2 * ((S ^ 2 - 2 * S + 7) / 2)) * T := by ring
        _ = 2 * ∑ i ∈ Finset.Ico 1 n, a n i + 2 * an n + (S ^ 2 - 2 * S + 7) * T := by rw [h2b]
    omega
  have hodd_deg : ¬ Even n → d n = ∑ i ∈ Finset.Ico 1 n, a n i + 2 * a n n +
      (S ^ 2 - 4 * S + 11) / 2 * a n (n + 1) := by
    intro ho
    rw [ha_n, ha_np1]
    rw [if_neg ho] at h4T
    have hsq2 : 4 * S ≤ S ^ 2 := by nlinarith only [hS7]
    have h2dvd : 2 ∣ S ^ 2 - 4 * S + 11 := by
      set q := S / 2
      have hq : S = 2 * q + 1 := by omega
      have hqle : 2 * q ≤ 2 * q ^ 2 := by nlinarith only [hq, hS7]
      have hsub : S ^ 2 - 4 * S + 11 = 2 * (2 * q ^ 2 - 2 * q + 4) := by
        zify [hsq2, hqle]; rw [hq]; push_cast; ring
      exact ⟨_, hsub⟩
    have h2b : 2 * ((S ^ 2 - 4 * S + 11) / 2) = S ^ 2 - 4 * S + 11 :=
      Nat.mul_div_cancel' h2dvd
    have h3d : 3 * d n = 2 * ((S - 2) * x n) + 4 * an n + (S ^ 2 - 4 * S + 11) * T := by
      rw [hd_def, hx_eq, han_def]
      exact odd_deg_alg S T hS7 h4T
    have h2rhs : 2 * (∑ i ∈ Finset.Ico 1 n, a n i + 2 * an n + (S ^ 2 - 4 * S + 11) / 2 * T) =
        2 * ∑ i ∈ Finset.Ico 1 n, a n i + 4 * an n + (S ^ 2 - 4 * S + 11) * T := by
      calc
        2 * (∑ i ∈ Finset.Ico 1 n, a n i + 2 * an n + (S ^ 2 - 4 * S + 11) / 2 * T)
            = 2 * ∑ i ∈ Finset.Ico 1 n, a n i + 4 * an n +
                (2 * ((S ^ 2 - 4 * S + 11) / 2)) * T := by ring
        _ = 2 * ∑ i ∈ Finset.Ico 1 n, a n i + 4 * an n + (S ^ 2 - 4 * S + 11) * T := by rw [h2b]
    omega
  exact ⟨h4_even, h4_odd, hd_dvd, ha_pos, hwell, hd_eq, hd_sub_sum, heven_deg, hodd_deg⟩
