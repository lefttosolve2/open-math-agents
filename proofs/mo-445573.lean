import OMAStatements.S_mo_445573
open OMA.S_mo_445573
open Filter Topology

private lemma abundancy_bound {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (hd' : 1 < d) :
    1 + (d : ℝ)⁻¹ ≤ abundancy n := by
  classical
  have hs : ({1, d} : Finset ℕ) ⊆ n.divisors := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k : ℕ => (k : ℝ)⁻¹) hs (fun k _ _ => by positivity)
  have hne : (1 : ℕ) ∉ ({d} : Finset ℕ) := by simpa using hd'.ne
  simpa [abundancy, Finset.sum_insert hne] using hsum

private lemma abundancy_positive {n : ℕ} (hn : 0 < n) : 0 < abundancy n := by
  unfold abundancy
  exact Finset.sum_pos' (fun d _ => by positivity)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩, by norm_num⟩

private lemma abundancy_mul_coprime {m n : ℕ} (h : m.Coprime n) :
    abundancy (m * n) = abundancy m * abundancy n := by
  unfold abundancy
  rw [h.divisors_mul, Finset.sum_map, Finset.sum_mul_sum]
  change (∑ p ∈ (m.divisors ×ˢ n.divisors).attach,
    ((p.val.1 * p.val.2 : ℕ) : ℝ)⁻¹) =
      ∑ i ∈ m.divisors, ∑ j ∈ n.divisors, (i : ℝ)⁻¹ * (j : ℝ)⁻¹
  simp only [Nat.cast_mul, mul_inv_rev, mul_comm ((_: ℝ)⁻¹) ((_: ℝ)⁻¹)]
  rw [← Finset.sum_product m.divisors n.divisors
    (fun p => (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹)]
  exact Finset.sum_attach (m.divisors ×ˢ n.divisors)
    (fun p => (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹)

private lemma abundancy_coprime_of_small {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : abundancy n < 1 + (m : ℝ)⁻¹) : m.Coprime n := by
  change m.gcd n = 1
  by_contra hne
  have hg : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n hm
  have hg' : 1 < m.gcd n := by omega
  have hgm : m.gcd n ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)
  have hgmr : ((m.gcd n : ℕ) : ℝ) ≤ m := by exact_mod_cast hgm
  have hgr : (0 : ℝ) < (m.gcd n : ℕ) := by exact_mod_cast hg
  have hi : (m : ℝ)⁻¹ ≤ ((m.gcd n : ℕ) : ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hgr hgmr
  have hb := abundancy_bound hn (Nat.gcd_dvd_right m n) hg'
  linarith

private noncomputable def abundancyInterval (a b : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => a < abundancy n ∧ abundancy n ≤ b)

private lemma abundancyInterval_card {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    ((abundancyInterval a b N).card : ℝ) = countAt b N - countAt a N := by
  classical
  let s := (Finset.Icc 1 N).filter (fun n => abundancy n ≤ a)
  let t := (Finset.Icc 1 N).filter (fun n => abundancy n ≤ b)
  have hst : s ⊆ t := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.trans hab⟩
  have heq : abundancyInterval a b N = t \ s := by
    ext n
    simp only [abundancyInterval, Finset.mem_sdiff, Finset.mem_filter, s, t]
    constructor
    · rintro ⟨hn, ha, hb⟩
      exact ⟨⟨hn, hb⟩, fun hs => (not_le_of_gt ha) hs.2⟩
    · rintro ⟨⟨hn, hb⟩, hs⟩
      exact ⟨hn, lt_of_not_ge (fun ha => hs ⟨hn, ha⟩), hb⟩
  rw [heq, Finset.card_sdiff_of_subset hst, Nat.cast_sub (Finset.card_le_card hst)]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_445573.main := by
  classical
  intro F hF m hm h hh hsmall
  have hp := abundancy_positive hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsmall' : h / abundancy m < (m : ℝ)⁻¹ := by
    apply (div_lt_iff₀ hp).2
    simpa [div_eq_mul_inv, mul_comm] using hsmall
  have hlow : 1 ≤ 1 + h / abundancy m := by
    linarith [div_pos hh hp]
  have hhigh : abundancy m ≤ abundancy m + h := by linarith
  have hc (N : ℕ) :
      countAt (1 + h / abundancy m) N - countAt 1 N ≤
        countAt (abundancy m + h) (m * N) - countAt (abundancy m) (m * N) := by
    rw [← abundancyInterval_card hlow, ← abundancyInterval_card hhigh]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun n => m * n)
    · intro n hn
      change n ∈ abundancyInterval 1 (1 + h / abundancy m) N at hn
      change m * n ∈ abundancyInterval (abundancy m) (abundancy m + h) (m * N)
      simp only [abundancyInterval, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      rcases hn with ⟨⟨hn₁, hn₂⟩, ha, hb⟩
      have hnpos : 0 < n := hn₁
      have hmn := abundancy_coprime_of_small hm hnpos (hb.trans_lt (by linarith))
      rw [abundancy_mul_coprime hmn]
      refine ⟨⟨Nat.mul_pos hm hnpos, Nat.mul_le_mul_left m hn₂⟩, ?_, ?_⟩
      · nlinarith
      · have hb' : abundancy n - 1 ≤ h / abundancy m := by linarith
        have hh' := (le_div_iff₀ hp).1 hb'
        nlinarith
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hm hab
  have hmTop : Tendsto (fun N : ℕ => m * N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with N hN
    exact hN.trans (by simpa using Nat.mul_le_mul_right N (show 1 ≤ m from hm))
  have hl := (((hF (1 + h / abundancy m)).sub (hF 1)).div_const (m : ℝ))
  have hr := ((hF (abundancy m + h)).sub (hF (abundancy m))).comp hmTop
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards with N
  change (countAt (1 + h / abundancy m) N / (N : ℝ) - countAt 1 N / (N : ℝ)) /
      (m : ℝ) ≤ countAt (abundancy m + h) (m * N) / ((m * N : ℕ) : ℝ) -
        countAt (abundancy m) (m * N) / ((m * N : ℕ) : ℝ)
  rw [← sub_div, ← sub_div, Nat.cast_mul, div_div, mul_comm (N : ℝ) (m : ℝ)]
  exact div_le_div_of_nonneg_right (hc N) (by positivity)
