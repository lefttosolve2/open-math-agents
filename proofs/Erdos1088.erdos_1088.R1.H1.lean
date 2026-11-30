import OMAReductions.R_Erdos1088_erdos_1088_R1

-- Credit: @Oceanswave
/-! `Nat.sInf_le`, `Sym2.card_image_offDiag` distance-injectivity, and `Real.logb 2` bound bridge
(`Erdos1088.erdos_1088.R1.H1`). -/

open Filter
open scoped EuclideanGeometry Classical

private lemma pairwiseDistancesDistinct_of_inj {d : ℕ} {A : Finset (ℝ^d)}
    (hinj : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A,
      a ≠ b → c ≠ e → dist a b = dist c e → s(a, b) = s(c, e)) :
    Erdos1088.PairwiseDistancesDistinct A := by
  unfold Erdos1088.PairwiseDistancesDistinct distinctDistances distanceSet
  let symOff : Finset (Sym2 (ℝ^d)) := A.offDiag.image (fun p => s(p.1, p.2))
  have hsym_card : symOff.card = A.card.choose 2 := Sym2.card_image_offDiag A
  have hdist_eq : A.offDiag.image (fun p => dist p.1 p.2) =
      symOff.image (fun q => dist q.out.1 q.out.2) := by
    ext r
    simp only [Finset.mem_image, symOff, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      refine ⟨s(a, b), ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩, ?_⟩
      have hout : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) := Quot.out_eq _
      rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, dist_comm]
    · rintro ⟨q, ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩, rfl⟩
      have hout : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) := Quot.out_eq _
      rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(a, b), ⟨ha, hb, hab⟩, by rw [h1, h2]⟩
      · exact ⟨(a, b), ⟨ha, hb, hab⟩, by rw [h1, h2, dist_comm]⟩
  have hsym_inj : Set.InjOn (fun q : Sym2 (ℝ^d) => dist q.out.1 q.out.2) (symOff : Set (Sym2 (ℝ^d))) := by
    intro q₁ hq₁ q₂ hq₂ hdist
    obtain ⟨⟨a, b⟩, hab_mem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
    obtain ⟨⟨c, e⟩, hce_mem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hab_mem
    obtain ⟨hc, he, hce⟩ := Finset.mem_offDiag.mp hce_mem
    have h1 : dist (s(a, b)).out.1 (s(a, b)).out.2 = dist a b := by
      have hout : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) := Quot.out_eq _
      rcases Sym2.eq_iff.mp hout with ⟨u, v⟩ | ⟨u, v⟩
      · rw [u, v]
      · rw [u, v, dist_comm]
    have h2 : dist (s(c, e)).out.1 (s(c, e)).out.2 = dist c e := by
      have hout : s((s(c, e)).out.1, (s(c, e)).out.2) = s(c, e) := Quot.out_eq _
      rcases Sym2.eq_iff.mp hout with ⟨u, v⟩ | ⟨u, v⟩
      · rw [u, v]
      · rw [u, v, dist_comm]
    dsimp only at hdist
    rw [h1, h2] at hdist
    exact hinj a ha b hb c hc e he hab hce hdist
  rw [hdist_eq, Finset.card_image_of_injOn hsym_inj, hsym_card]

theorem OMA.solution : OMA.R_Erdos1088_erdos_1088_R1.H1 := by
  intro h2 n hn
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
  obtain ⟨D, hD⟩ := h2 n hn (k + 1) (by omega)
  rw [eventually_atTop]
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨m, hnm, hmk, hforce⟩ := hD d hd
  have hm_mem : m ∈ Erdos1088.cardSet d n := by
    refine ⟨hnm, fun S hS => ?_⟩
    obtain ⟨A, hAS, hAcard, hAinj⟩ := hforce S hS
    exact ⟨A, hAS, hAcard, pairwiseDistancesDistinct_of_inj hAinj⟩
  have hf_le_m : Erdos1088.f d n ≤ m := Nat.sInf_le hm_mem
  have hf_pow : (Erdos1088.f d n) ^ (k + 1) ≤ 2 ^ d :=
    (Nat.pow_le_pow_left hf_le_m (k + 1)).trans hmk
  have hlog_nonneg : 0 ≤ Real.logb 2 (Erdos1088.f d n : ℝ) := by
    rcases eq_or_ne (Erdos1088.f d n) 0 with h0 | hne
    · rw [h0, Nat.cast_zero, Real.logb_zero]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ Erdos1088.f d n))
  have hlog_le : ((k + 1 : ℕ) : ℝ) * Real.logb 2 (Erdos1088.f d n : ℝ) ≤ (d : ℝ) := by
    rcases eq_or_ne (Erdos1088.f d n) 0 with h0 | hne
    · rw [h0, Nat.cast_zero, Real.logb_zero, mul_zero]
      positivity
    · have hf_pos : (0 : ℝ) < (Erdos1088.f d n : ℝ) := by exact_mod_cast (by omega : 0 < Erdos1088.f d n)
      have hpow_r : (Erdos1088.f d n : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ d := by exact_mod_cast hf_pow
      have h1 : Real.logb 2 ((Erdos1088.f d n : ℝ) ^ (k + 1)) ≤ Real.logb 2 ((2 : ℝ) ^ d) :=
        Real.logb_le_logb_of_le (by norm_num) (pow_pos hf_pos _) hpow_r
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact h1
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hdiv : Real.logb 2 (Erdos1088.f d n : ℝ) ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (d : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hk_pos]
    linarith
  have hinv : 1 / ((k + 1 : ℕ) : ℝ) ≤ c := by simpa [Nat.cast_add, Nat.cast_one] using hk.le
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (by positivity)]
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
  nlinarith
