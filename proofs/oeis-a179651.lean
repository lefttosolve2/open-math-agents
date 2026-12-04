import OMAStatements.S_oeis_a179651
import Mathlib

namespace OMA.X_oeis_a179651
open OMA.S_oeis_a179651 Filter

theorem mul_prac {n m : ℕ} (hn : IsPractical n) (hm : 0 < m)
    (hT : ∀ r < m, ∃ T ⊆ n.divisors, ∑ i ∈ T, i = r ∧ ∀ x ∈ T, ¬ m ∣ x) :
    IsPractical (n * m) := by
  obtain ⟨hn0, hn⟩ := hn
  refine ⟨Nat.mul_pos hn0 hm, fun k hk => ?_⟩
  have hq : k / m ≤ n := by
    rw [mul_comm] at hk
    exact Nat.div_le_of_le_mul hk
  obtain ⟨S, hS, hSs⟩ := hn (k / m) hq
  obtain ⟨T, hT1, hT2, hT3⟩ := hT (k % m) (Nat.mod_lt _ hm)
  refine ⟨S.image (· * m) ∪ T, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      have := Nat.mem_divisors.mp (hS hd)
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right this.1 m, (Nat.mul_pos hn0 hm).ne'⟩
    · have := Nat.mem_divisors.mp (hT1 h)
      exact Nat.mem_divisors.mpr ⟨Dvd.dvd.mul_right this.1 m, (Nat.mul_pos hn0 hm).ne'⟩
  · rw [Finset.sum_union, Finset.sum_image, ← Finset.sum_mul, hSs, hT2]
    · exact Nat.div_add_mod' k m
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hm hab
    · rw [Finset.disjoint_left]
      intro x hx hxT
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
      exact hT3 _ hxT (Dvd.intro_left d rfl)

theorem two_dvd_of_prac {p : ℕ} (hp : IsPractical p) (h2 : 2 ≤ p) : 2 ∣ p := by
  obtain ⟨s, hs, hsum⟩ := hp.2 2 h2
  by_contra hc
  have hsub : s ⊆ {1} := by
    intro x hx
    have hx1 : x ≤ 2 := hsum ▸ Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx
    have hxd := Nat.mem_divisors.mp (hs hx)
    have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hxd.1 (by omega)
    have : x ≠ 2 := fun h => hc (h ▸ hxd.1)
    simp only [Finset.mem_singleton]
    omega
  have := Finset.sum_le_sum_of_subset (f := fun i => i) hsub
  simp only [Finset.sum_singleton] at this
  omega

theorem prac_two_three (b : ℕ) : IsPractical (2 * 3 ^ b) := by
  induction b with
  | zero => simpa using two_pow_isPractical 1
  | succ b ih =>
    rw [pow_succ, ← mul_assoc]
    refine mul_prac ih (by norm_num) (fun r hr => ?_)
    have h2 : (2:ℕ) ∈ (2 * 3 ^ b).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_mul_right 2 _, by positivity⟩
    have h1 : (1:ℕ) ∈ (2 * 3 ^ b).divisors :=
      Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩
    interval_cases r
    · exact ⟨∅, by simp, by simp, by simp⟩
    · exact ⟨{1}, Finset.singleton_subset_iff.mpr h1, by simp, by simp⟩
    · exact ⟨{2}, Finset.singleton_subset_iff.mpr h2, by simp, by simp⟩

theorem prac_x (j : ℕ) : IsPractical (2 * (3 ^ 2 ^ (j+1) - 1)) := by
  induction j with
  | zero =>
    have e : 2 * (3 ^ 2 ^ (0+1) - 1) = 2 ^ 4 := by norm_num
    rw [e]; exact two_pow_isPractical 4
  | succ j ih =>
    have hy9 : 9 ≤ 3 ^ 2 ^ (j+1) := by
      have h2 : 2 ≤ 2 ^ (j+1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ 2 ^ (j+1) := Nat.pow_le_pow_right (by norm_num) h2
    have heq : 3 ^ 2 ^ (j+1+1) = 3 ^ 2 ^ (j+1) * 3 ^ 2 ^ (j+1) := by
      rw [← pow_add, pow_succ 2 (j+1), mul_two]
    generalize 3 ^ 2 ^ (j+1) = y at hy9 heq ih
    have hfac : 2 * (y * y - 1) = 2 * (y - 1) * (y + 1) := by
      obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      have e1 : (z+1)*(z+1) = z*(z+2) + 1 := by ring
      rw [e1, Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring
    rw [heq, hfac]
    refine mul_prac ih (by omega) (fun r hr => ?_)
    obtain ⟨T, hT, hTs⟩ := ih.2 r (by omega)
    refine ⟨T, hT, hTs, fun x hx hdx => ?_⟩
    have hxd := (Nat.mem_divisors.mp (hT hx)).1
    have h1 : y + 1 ∣ 2 * (y - 1) := dvd_trans hdx hxd
    have h2 : y + 1 ∣ 2 * (y - 1) + 4 := by
      have e : 2 * (y - 1) + 4 = (y + 1) * 2 := by omega
      rw [e]; exact dvd_mul_right _ _
    have h4 : y + 1 ∣ 4 := (Nat.dvd_add_right h1).mp h2
    have := Nat.le_of_dvd (by norm_num) h4
    omega

theorem not_prac (i t Q : ℕ) (hi : 0 < i) (hS : ∑ d ∈ i.divisors, d < Q)
    (htQ : ∀ d, d ∣ t → 1 < d → Q < d) (ht : 1 < t) : ¬ IsPractical (i * t) := by
  intro hp
  have hQt : Q < t := htQ t dvd_rfl ht
  have hit : t ≤ i * t := Nat.le_mul_of_pos_left t hi
  obtain ⟨s, hs, hsum⟩ := hp.2 (∑ d ∈ i.divisors, d + 1) (by omega)
  have hsub : s ⊆ i.divisors := by
    intro x hx
    have hxle : x ≤ ∑ d ∈ i.divisors, d + 1 :=
      hsum ▸ Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
    have hxd := Nat.mem_divisors.mp (hs hx)
    have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hxd.1 (by omega)
    have hg : Nat.gcd x t = 1 := by
      by_contra hg
      have h1 : 1 < Nat.gcd x t := by
        have := Nat.gcd_pos_of_pos_left t hx0
        omega
      have h3 := htQ _ (Nat.gcd_dvd_right x t) h1
      have h4 := Nat.le_of_dvd hx0 (Nat.gcd_dvd_left x t)
      omega
    have : x ∣ i := Nat.Coprime.dvd_of_dvd_mul_right hg hxd.1
    exact Nat.mem_divisors.mpr ⟨this, hi.ne'⟩
  have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  omega

theorem sigma_le (i : ℕ) : ∑ d ∈ i.divisors, d ≤ i * i := by
  calc ∑ d ∈ i.divisors, d ≤ ∑ d ∈ i.divisors, i :=
        Finset.sum_le_sum (fun d hd => Nat.divisor_le hd)
    _ = i.divisors.card * i := by simp
    _ ≤ i * i := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self i)

theorem window (G i : ℕ) (hi : 0 < i) (hiG : i ≤ G) :
    ¬ IsPractical ((G * G + 1).factorial ^ 2 + i) := by
  have hiQ : i ≤ G * G + 1 := by nlinarith
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hi hiQ
  have hF := Nat.factorial_pos (G * G + 1)
  have heq : (G * G + 1).factorial ^ 2 + i = i * ((G * G + 1).factorial * c + 1) := by
    have : (G * G + 1).factorial * (G * G + 1).factorial
        = (G * G + 1).factorial * (i * c) := by rw [← hc]
    rw [pow_two, this]; ring
  rw [heq]
  refine not_prac i _ (G * G + 1) hi ?_ ?_ ?_
  · calc _ ≤ i * i := sigma_le i
      _ ≤ G * G := Nat.mul_le_mul hiG hiG
      _ < G * G + 1 := by omega
  · intro d hd hd1
    by_contra hle
    simp only [not_lt] at hle
    have h1 : d ∣ (G * G + 1).factorial * c :=
      Dvd.dvd.mul_right (Nat.dvd_factorial (by omega) hle) c
    have h2 := (Nat.dvd_add_right h1).mp hd
    have := Nat.le_of_dvd one_pos h2
    omega
  · have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc; omega
      · exact h
    have : 1 ≤ (G * G + 1).factorial * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega

theorem gap_ge (n : ℕ) (hn : 1 ≤ n) : 2 ≤ a n := by
  have hinf := infinite_practicals
  have hm : StrictMono practical := Nat.nth_strictMono hinf
  have hp0 : IsPractical (practical 0) := Nat.nth_mem_of_infinite hinf 0
  have hpn : IsPractical (practical n) := Nat.nth_mem_of_infinite hinf n
  have hpn1 : IsPractical (practical (n+1)) := Nat.nth_mem_of_infinite hinf (n+1)
  have h0 : 0 < practical 0 := hp0.1
  have h1 : practical 0 < practical n := hm (by omega)
  have h2 : practical n < practical (n+1) := hm (by omega)
  have e1 := two_dvd_of_prac hpn (by omega)
  have e2 := two_dvd_of_prac hpn1 (by omega)
  show 2 ≤ practical (n + 1) - practical n
  omega

theorem exists_gap_two (N0 : ℕ) : ∃ n ≥ N0, a n = 2 := by
  classical
  have hinf := infinite_practicals
  have hK : practical N0 + 1 < 3 ^ 2 ^ (practical N0 + 1) := by
    calc practical N0 + 1 < 2 ^ (practical N0 + 1) := Nat.lt_two_pow_self
      _ < 3 ^ 2 ^ (practical N0 + 1) := Nat.lt_pow_self (by norm_num)
  have hx := prac_x (practical N0)
  generalize hy : 3 ^ 2 ^ (practical N0 + 1) = y at hK hx
  have hx2 : IsPractical (2 * (y - 1) + 2) := by
    have e : 2 * (y - 1) + 2 = 2 * 3 ^ 2 ^ (practical N0 + 1) := by rw [hy]; omega
    rw [e]; exact prac_two_three _
  have hodd : ¬ IsPractical (2 * (y - 1) + 1) := by
    intro h
    have := two_dvd_of_prac h (by omega)
    omega
  have hpK : IsPractical (practical N0) := Nat.nth_mem_of_infinite hinf N0
  have hcK : Nat.count IsPractical (practical N0) = N0 := Nat.count_nth_of_infinite hinf N0
  have hc1 : Nat.count IsPractical (practical N0 + 1) = N0 + 1 := by
    rw [Nat.count_succ, hcK, if_pos hpK]
  have hmono : Nat.count IsPractical (practical N0 + 1) ≤ Nat.count IsPractical (2 * (y - 1)) :=
    Nat.count_monotone _ (by omega)
  have hcx1 : Nat.count IsPractical (2 * (y - 1) + 1) = Nat.count IsPractical (2 * (y - 1)) + 1 := by
    rw [Nat.count_succ, if_pos hx]
  have hcx2 : Nat.count IsPractical (2 * (y - 1) + 2) = Nat.count IsPractical (2 * (y - 1)) + 1 := by
    rw [show 2 * (y - 1) + 2 = 2 * (y - 1) + 1 + 1 by ring, Nat.count_succ, hcx1, if_neg hodd]
  refine ⟨Nat.count IsPractical (2 * (y - 1)), by omega, ?_⟩
  have e1 : practical (Nat.count IsPractical (2 * (y - 1))) = 2 * (y - 1) := Nat.nth_count hx
  have e2 : practical (Nat.count IsPractical (2 * (y - 1)) + 1) = 2 * (y - 1) + 2 := by
    rw [← hcx2]; exact Nat.nth_count hx2
  unfold a
  rw [e1, e2]
  omega

theorem liminf_two : Filter.liminf (fun n : ℕ => (a n : ℝ)) atTop = 2 := by
  rw [Filter.liminf_eq]
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    exact_mod_cast gap_ge n hn
  · intro b hb
    simp only [Set.mem_ofPred_eq, Filter.eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    obtain ⟨n, hn, h2⟩ := exists_gap_two N
    have := hN n hn
    rw [h2] at this
    exact_mod_cast this

theorem unbdd : ¬ BddAbove (Set.range a) := by
  classical
  rintro ⟨B, hB⟩
  have hinf := infinite_practicals
  have hF := Nat.factorial_pos ((B + 1) * (B + 1) + 1)
  have h1 : IsPractical 1 := by simpa using two_pow_isPractical 0
  have hc2 : 1 ≤ Nat.count IsPractical 2 := by
    have := Nat.count_lt_count_succ_iff.mpr h1
    show 1 ≤ Nat.count IsPractical (1 + 1)
    omega
  have hcm : Nat.count IsPractical 2 ≤
      Nat.count IsPractical (((B + 1) * (B + 1) + 1).factorial ^ 2 + 1) :=
    Nat.count_monotone _ (by nlinarith)
  generalize hN : ((B + 1) * (B + 1) + 1).factorial ^ 2 = N at hcm
  generalize hc : Nat.count IsPractical (N + 1) = c at hcm
  have hlt : practical (c - 1) < N + 1 := by
    unfold practical
    exact Nat.nth_lt_of_lt_count (by omega)
  have hge : N + 1 ≤ practical c := by
    unfold practical
    rw [← hc]
    exact Nat.le_nth_count hinf (N + 1)
  have hpc : IsPractical (practical c) := Nat.nth_mem_of_infinite hinf c
  have hbig : N + (B + 1) < practical c := by
    by_contra hle
    simp only [not_lt] at hle
    have hw := window (B + 1) (practical c - N) (by omega) (by omega)
    rw [hN, show N + (practical c - N) = practical c by omega] at hw
    exact hw hpc
  have hB' := hB ⟨c - 1, rfl⟩
  unfold a at hB'
  rw [show c - 1 + 1 = c by omega] at hB'
  omega

end OMA.X_oeis_a179651

open OMA.X_oeis_a179651 in
theorem OMA.solution : type_of% @OMA.S_oeis_a179651.main := by
  exact ⟨liminf_two, unbdd⟩
