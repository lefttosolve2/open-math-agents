import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H4_R1
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R4.H4.R1.H1`

Proves the unconditional logarithmic `W`-coprime Turán–Kubilius comparison lemma for arbitrary
1-bounded sequences `a : ℕ → ℝ` via:
1. Unboundedness of `∑_{q ∈ (H₁, H₂] ∩ ℙ} 1 / q` from `one_half_le_sum_primes_ge_one_div`;
2. Unboundedness of `∑_{m ∈ (H₃, H₄], (m, W) = 1} 1 / m` via progressions `k * W + 1`;
3. An elementary boundary-shift estimate `|∑_{m ∈ M₂} a(d*m)/m - ∑_{r ∈ M₂, d ∣ r} d*a(r)/r| ≤ 2*d`;
4. Second-moment cancellation for `ω_{P₁}(r) - W₁` followed by Cauchy–Schwarz.
-/

namespace OMA.ChowlaTuranKubiliusH1

private lemma coprime_mul_add_one (t W : ℕ) : Nat.Coprime (t * W + 1) W := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd (t * W + 1) W ∣ t * W + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (t * W + 1) W ∣ t * W := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) t
  have h3 : Nat.gcd (t * W + 1) W ∣ 1 := by
    have hsub := Nat.dvd_sub h1 h2
    rwa [Nat.add_sub_cancel_left] at hsub
  exact Nat.dvd_one.mp h3

private lemma sum_primes_ge_step (H : ℕ) :
    ∃ H' : ℕ, H ≤ H' ∧
      (1 / 2 : ℝ) ≤ ∑ p ∈ (Finset.Ioc H H').filter Nat.Prime, 1 / (p : ℝ) := by
  let k := H + 1
  let B := 4 ^ (k.primesBelow.card + 1)
  refine ⟨max H B, le_max_left _ _, ?_⟩
  have hsub : B.succ.primesBelow \ k.primesBelow ⊆ (Finset.Ioc H (max H B)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have hp1 := Nat.mem_primesBelow.mp hp.1
    have hp2 : ¬ (p < k ∧ p.Prime) := fun h => hp.2 (Nat.mem_primesBelow.mpr h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp1.2⟩
    · by_contra hle
      exact hp2 ⟨by omega, hp1.2⟩
    · exact le_trans (Nat.lt_succ_iff.mp hp1.1) (le_max_right H B)
  exact (one_half_le_sum_primes_ge_one_div k).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)

private lemma sum_primes_unbounded (H₁ : ℕ) (M : ℝ) :
    ∃ L₂ : ℕ, ∀ H₂ : ℕ, L₂ ≤ H₂ →
      M ≤ ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ) := by
  have hnat : ∀ n : ℕ, ∃ L : ℕ, H₁ ≤ L ∧
      (n : ℝ) / 2 ≤ ∑ p ∈ (Finset.Ioc H₁ L).filter Nat.Prime, 1 / (p : ℝ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨H₁, le_rfl, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨L, hHL, hsum⟩ := ih
      obtain ⟨L', hLL', hstep⟩ := sum_primes_ge_step L
      refine ⟨L', le_trans hHL hLL', ?_⟩
      have hdisj : Disjoint ((Finset.Ioc H₁ L).filter Nat.Prime)
          ((Finset.Ioc L L').filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
        omega
      have hunion : ((Finset.Ioc H₁ L).filter Nat.Prime) ∪ ((Finset.Ioc L L').filter Nat.Prime) ⊆
          (Finset.Ioc H₁ L').filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_union.mp hp with h | h
        · have hf := Finset.mem_filter.mp h
          have hi := Finset.mem_Ioc.mp hf.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi.1, le_trans hi.2 hLL'⟩, hf.2⟩
        · have hf := Finset.mem_filter.mp h
          have hi := Finset.mem_Ioc.mp hf.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hHL hi.1, hi.2⟩, hf.2⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        hunion (fun _ _ _ => by positivity)
      rw [Finset.sum_union hdisj] at hle
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
  obtain ⟨L, _, hL⟩ := hnat n
  refine ⟨L, fun H₂ hH₂ => ?_⟩
  have hsub : (Finset.Ioc H₁ L).filter Nat.Prime ⊆ (Finset.Ioc H₁ H₂).filter Nat.Prime := by
    intro p hp
    have hf := Finset.mem_filter.mp hp
    have hi := Finset.mem_Ioc.mp hf.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi.1, le_trans hi.2 hH₂⟩, hf.2⟩
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    hsub (fun _ _ _ => by positivity)
  linarith

private lemma sum_coprime_step {W : ℕ} (hW : 1 ≤ W) (H : ℕ) (hH : 1 ≤ H) :
    ∃ H' : ℕ, H ≤ H' ∧
      1 / (2 * (W : ℝ)) ≤
        ∑ m ∈ (Finset.Ioc H H').filter (fun m => Nat.Coprime m W), 1 / (m : ℝ) := by
  let H' := 2 * H * W
  have hHH' : H ≤ H' := by
    have : H ≤ 2 * H * 1 := by omega
    exact le_trans this (Nat.mul_le_mul_left (2 * H) hW)
  refine ⟨H', hHH', ?_⟩
  let f : ℕ → ℕ := fun t => (H + t) * W + 1
  have hinj : Set.InjOn f (Finset.range H : Set ℕ) := by
    intro a _ b _ hab
    dsimp only [f] at hab
    have hmul : (H + a) * W = (H + b) * W := by omega
    have hadd : H + a = H + b := Nat.eq_of_mul_eq_mul_right (by omega) hmul
    omega
  have himg : (Finset.range H).image f ⊆ (Finset.Ioc H H').filter (fun m => Nat.Coprime m W) := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    have htlt : t < H := Finset.mem_range.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, coprime_mul_add_one (H + t) W⟩
    · dsimp only [f]
      have : H * 1 ≤ (H + t) * W := Nat.mul_le_mul (by omega) hW
      omega
    · dsimp only [f, H']
      have h1 : H + t + 1 ≤ 2 * H := by omega
      have h2 : (H + t + 1) * W ≤ 2 * H * W := Nat.mul_le_mul_right W h1
      have h3 : (H + t) * W + 1 ≤ (H + t) * W + W := by omega
      have h4 : (H + t) * W + W = (H + t + 1) * W := by ring
      omega
  have hsum_img : ∑ m ∈ (Finset.range H).image f, 1 / (m : ℝ) =
      ∑ t ∈ Finset.range H, 1 / (f t : ℝ) :=
    Finset.sum_image fun a ha b hb h => hinj ha hb h
  have hterm : ∀ t ∈ Finset.range H, 1 / (H' : ℝ) ≤ 1 / (f t : ℝ) := by
    intro t ht
    have htlt : t < H := Finset.mem_range.mp ht
    have hft_pos : (0 : ℝ) < (f t : ℝ) := by dsimp [f]; positivity
    have hft_le : f t ≤ H' := by
      have h1 : (H + t + 1) * W ≤ 2 * H * W := Nat.mul_le_mul_right W (by omega)
      have h2 : (H + t) * W + 1 ≤ (H + t) * W + W := by omega
      have h3 : (H + t) * W + W = (H + t + 1) * W := by ring
      dsimp only [f, H']
      omega
    exact one_div_le_one_div_of_le hft_pos (by exact_mod_cast hft_le)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  have hcalc : (1 : ℝ) / (2 * (W : ℝ)) ≤ ∑ t ∈ Finset.range H, 1 / (f t : ℝ) := by
    calc (1 : ℝ) / (2 * (W : ℝ))
        = (H : ℝ) * (1 / (H' : ℝ)) := by
          dsimp only [H']; push_cast; field_simp [hHpos.ne', hWpos.ne']
      _ = ∑ _t ∈ Finset.range H, 1 / (H' : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range H, 1 / (f t : ℝ) := Finset.sum_le_sum hterm
  exact hcalc.trans (hsum_img ▸ Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity))

private lemma sum_coprime_unbounded {W : ℕ} (hW : 1 ≤ W) (H₃ : ℕ) (hH₃ : 1 ≤ H₃) (M : ℝ) :
    ∃ L₄ : ℕ, H₃ ≤ L₄ ∧ ∀ H₄ : ℕ, L₄ ≤ H₄ →
      M ≤ ∑ m ∈ (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W), 1 / (m : ℝ) := by
  have hnat : ∀ n : ℕ, ∃ L : ℕ, H₃ ≤ L ∧
      (n : ℝ) / (2 * (W : ℝ)) ≤
        ∑ m ∈ (Finset.Ioc H₃ L).filter (fun m => Nat.Coprime m W), 1 / (m : ℝ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨H₃, le_rfl, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨L, hHL, hsum⟩ := ih
      obtain ⟨L', hLL', hstep⟩ := sum_coprime_step hW L (le_trans hH₃ hHL)
      refine ⟨L', le_trans hHL hLL', ?_⟩
      have hdisj : Disjoint ((Finset.Ioc H₃ L).filter (fun m => Nat.Coprime m W))
          ((Finset.Ioc L L').filter (fun m => Nat.Coprime m W)) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2).1).1
        omega
      have hunion : ((Finset.Ioc H₃ L).filter (fun m => Nat.Coprime m W)) ∪
          ((Finset.Ioc L L').filter (fun m => Nat.Coprime m W)) ⊆
          (Finset.Ioc H₃ L').filter (fun m => Nat.Coprime m W) := by
        intro m hm
        rcases Finset.mem_union.mp hm with h | h
        · have hf := Finset.mem_filter.mp h
          have hi := Finset.mem_Ioc.mp hf.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi.1, le_trans hi.2 hLL'⟩, hf.2⟩
        · have hf := Finset.mem_filter.mp h
          have hi := Finset.mem_Ioc.mp hf.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hHL hi.1, hi.2⟩, hf.2⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
        hunion (fun _ _ _ => by positivity)
      rw [Finset.sum_union hdisj] at hle
      have hadd : ((n + 1 : ℕ) : ℝ) / (2 * (W : ℝ)) =
          (n : ℝ) / (2 * (W : ℝ)) + 1 / (2 * (W : ℝ)) := by
        push_cast; rw [add_div]
      linarith
  have hWpos : (0 : ℝ) < 2 * (W : ℝ) := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (W : ℝ) * M)
  obtain ⟨L, hHL, hL⟩ := hnat n
  refine ⟨L, hHL, fun H₄ hH₄ => ?_⟩
  have hsub : (Finset.Ioc H₃ L).filter (fun m => Nat.Coprime m W) ⊆
      (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W) := by
    intro m hm
    have hf := Finset.mem_filter.mp hm
    have hi := Finset.mem_Ioc.mp hf.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi.1, le_trans hi.2 hH₄⟩, hf.2⟩
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
    hsub (fun _ _ _ => by positivity)
  have hMle : M ≤ (n : ℝ) / (2 * (W : ℝ)) := (le_div_iff₀ hWpos).mpr (by linarith)
  exact hMle.trans (hL.trans hmono)

private lemma boundary_mult_sum_le {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H)
    {s : Finset ℕ} (hs : s ⊆ (Finset.Ioc H (d * H)).filter (fun r => d ∣ r))
    (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1) :
    ∑ r ∈ s, |(d : ℝ) * a r / (r : ℝ)| ≤ (d : ℝ) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hcard : s.card ≤ H := by
    have himg : s ⊆ (Finset.Icc 1 H).image (fun m => d * m) := by
      intro r hr
      have hf := Finset.mem_filter.mp (hs hr)
      have hi := Finset.mem_Ioc.mp hf.1
      obtain ⟨m, rfl⟩ := hf.2
      refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hi
        · exact hm
      · exact Nat.le_of_mul_le_mul_left hi.2 (by omega)
    calc s.card ≤ ((Finset.Icc 1 H).image (fun m => d * m)).card := Finset.card_le_card himg
      _ ≤ (Finset.Icc 1 H).card := Finset.card_image_le
      _ = H := by simp
  calc ∑ r ∈ s, |(d : ℝ) * a r / (r : ℝ)|
      ≤ ∑ _r ∈ s, (d : ℝ) / (H : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hi := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs hr)).1
        have hr_ge : (H : ℝ) ≤ (r : ℝ) := by exact_mod_cast hi.1.le
        rw [abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
        calc (d : ℝ) * |a r| / (r : ℝ)
            ≤ (d : ℝ) * 1 / (r : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ha r) (Nat.cast_nonneg d))
                (Nat.cast_nonneg r)
          _ = (d : ℝ) / (r : ℝ) := by rw [mul_one]
          _ ≤ (d : ℝ) / (H : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg d) hHpos hr_ge
    _ = (s.card : ℝ) * ((d : ℝ) / (H : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H : ℝ) * ((d : ℝ) / (H : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (d : ℝ) := by field_simp [hHpos.ne']

private lemma dilated_sum_approx {W d H₃ H₄ : ℕ} (hd : 1 ≤ d) (hdW : Nat.Coprime d W)
    (hH₃ : 1 ≤ H₃) (hH₃₄ : H₃ ≤ H₄) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1) :
    let M₂ := (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W)
    |∑ m ∈ M₂, a (d * m) / (m : ℝ) -
      ∑ r ∈ M₂.filter (fun r => d ∣ r), (d : ℝ) * a r / (r : ℝ)| ≤ 2 * (d : ℝ) := by
  intro M₂
  let D₂ := (Finset.Ioc (d * H₃) (d * H₄)).filter (fun r => Nat.Coprime r W ∧ d ∣ r)
  let M₂d := M₂.filter (fun r => d ∣ r)
  have hbij : ∑ m ∈ M₂, a (d * m) / (m : ℝ) = ∑ r ∈ D₂, (d : ℝ) * a r / (r : ℝ) := by
    refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
    · intro m hm
      have hf := Finset.mem_filter.mp hm
      have hi := Finset.mem_Ioc.mp hf.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_lt_mul_of_pos_left hi.1 (by omega),
          Nat.mul_le_mul_left d hi.2⟩, hdW.mul_left hf.2, dvd_mul_right d m⟩
    · intro m₁ _ m₂ _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
    · intro r hr
      have hf := Finset.mem_filter.mp hr
      have hi := Finset.mem_Ioc.mp hf.1
      obtain ⟨m, rfl⟩ := hf.2.2
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨Nat.lt_of_mul_lt_mul_left hi.1, Nat.le_of_mul_le_mul_left hi.2 (by omega)⟩,
        hf.2.1.coprime_dvd_left (dvd_mul_left m d)⟩, rfl⟩
    · intro m _
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      rw [Nat.cast_mul, mul_div_mul_left _ _ hd0]
  rw [hbij]
  have hsplit : ∑ r ∈ D₂, (d : ℝ) * a r / (r : ℝ) - ∑ r ∈ M₂d, (d : ℝ) * a r / (r : ℝ) =
      ∑ r ∈ D₂ \ M₂d, (d : ℝ) * a r / (r : ℝ) - ∑ r ∈ M₂d \ D₂, (d : ℝ) * a r / (r : ℝ) := by
    have h1 : ∑ r ∈ D₂ \ (D₂ ∩ M₂d), (d : ℝ) * a r / (r : ℝ) +
        ∑ r ∈ D₂ ∩ M₂d, (d : ℝ) * a r / (r : ℝ) = ∑ r ∈ D₂, (d : ℝ) * a r / (r : ℝ) :=
      Finset.sum_sdiff Finset.inter_subset_left
    have h2 : ∑ r ∈ M₂d \ (D₂ ∩ M₂d), (d : ℝ) * a r / (r : ℝ) +
        ∑ r ∈ D₂ ∩ M₂d, (d : ℝ) * a r / (r : ℝ) = ∑ r ∈ M₂d, (d : ℝ) * a r / (r : ℝ) :=
      Finset.sum_sdiff Finset.inter_subset_right
    have he1 : D₂ \ (D₂ ∩ M₂d) = D₂ \ M₂d := by ext x; simp
    have he2 : M₂d \ (D₂ ∩ M₂d) = M₂d \ D₂ := by ext x; simp
    rw [he1] at h1
    rw [he2] at h2
    linarith
  rw [hsplit]
  have hsub1 : D₂ \ M₂d ⊆ (Finset.Ioc H₄ (d * H₄)).filter (fun r => d ∣ r) := by
    intro r hr
    have hmem := Finset.mem_sdiff.mp hr
    have hf := Finset.mem_filter.mp hmem.1
    have hi := Finset.mem_Ioc.mp hf.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hi.2⟩, hf.2.2⟩
    by_contra hle
    have hrH₃ : H₃ < r := lt_of_le_of_lt (Nat.le_mul_of_pos_left H₃ (by omega)) hi.1
    exact hmem.2 (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrH₃, by omega⟩, hf.2.1⟩, hf.2.2⟩)
  have hsub2 : M₂d \ D₂ ⊆ (Finset.Ioc H₃ (d * H₃)).filter (fun r => d ∣ r) := by
    intro r hr
    have hmem := Finset.mem_sdiff.mp hr
    have hf1 := Finset.mem_filter.mp hmem.1
    have hf2 := Finset.mem_filter.mp hf1.1
    have hi := Finset.mem_Ioc.mp hf2.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi.1, ?_⟩, hf1.2⟩
    by_contra hgt
    have hrH₄ : r ≤ d * H₄ := le_trans hi.2 (Nat.le_mul_of_pos_left H₄ (by omega))
    exact hmem.2 (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega, hrH₄⟩, hf2.2, hf1.2⟩)
  have hb1 : |∑ r ∈ D₂ \ M₂d, (d : ℝ) * a r / (r : ℝ)| ≤ (d : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (boundary_mult_sum_le hd (le_trans hH₃ hH₃₄) hsub1 a ha)
  have hb2 : |∑ r ∈ M₂d \ D₂, (d : ℝ) * a r / (r : ℝ)| ≤ (d : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (boundary_mult_sum_le hd hH₃ hsub2 a ha)
  have htri := abs_sub (∑ r ∈ D₂ \ M₂d, (d : ℝ) * a r / (r : ℝ))
    (∑ r ∈ M₂d \ D₂, (d : ℝ) * a r / (r : ℝ))
  linarith

private lemma mult_recip_approx {W d H₃ H₄ : ℕ} (hd : 1 ≤ d) (hdW : Nat.Coprime d W)
    (hH₃ : 1 ≤ H₃) (hH₃₄ : H₃ ≤ H₄) :
    let M₂ := (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W)
    |(∑ r ∈ M₂.filter (fun r => d ∣ r), 1 / (r : ℝ)) -
      (∑ m ∈ M₂, 1 / (m : ℝ)) / (d : ℝ)| ≤ 2 := by
  intro M₂
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := dilated_sum_approx hd hdW hH₃ hH₃₄ (fun _ => 1) (fun _ => by norm_num)
  dsimp only at h
  have h1 : ∑ r ∈ M₂.filter (fun r => d ∣ r), (d : ℝ) * 1 / (r : ℝ) =
      (d : ℝ) * ∑ r ∈ M₂.filter (fun r => d ∣ r), 1 / (r : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1, abs_sub_comm] at h
  have hdiv : |((d : ℝ) * ∑ r ∈ M₂.filter (fun r => d ∣ r), 1 / (r : ℝ) -
      ∑ m ∈ M₂, 1 / (m : ℝ)) / (d : ℝ)| ≤ 2 := by
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    linarith
  have hrew : ((d : ℝ) * ∑ r ∈ M₂.filter (fun r => d ∣ r), 1 / (r : ℝ) -
      ∑ m ∈ M₂, 1 / (m : ℝ)) / (d : ℝ) =
      (∑ r ∈ M₂.filter (fun r => d ∣ r), 1 / (r : ℝ)) - (∑ m ∈ M₂, 1 / (m : ℝ)) / (d : ℝ) := by
    field_simp [hd0.ne']
  rwa [hrew] at hdiv

end OMA.ChowlaTuranKubiliusH1

open OMA.ChowlaTuranKubiliusH1 in
theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H4_R1.H1 := by
  intro W hW ε hε H₁ hH₁
  obtain ⟨L₂, hL₂⟩ := sum_primes_unbounded H₁ (max 1 (16 / ε ^ 2))
  refine ⟨L₂, fun H₂ hH₂ H₃ hH₃ => ?_⟩
  set P₁ := (Finset.Ioc H₁ H₂).filter Nat.Prime
  set W₁ := ∑ q ∈ P₁, 1 / (q : ℝ)
  have hW₁_ge : max 1 (16 / ε ^ 2) ≤ W₁ := hL₂ H₂ hH₂
  have hW₁_pos : 0 < W₁ := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hW₁_ge)
  have hW₁_eps : 16 / ε ^ 2 ≤ W₁ := le_trans (le_max_right _ _) hW₁_ge
  let C : ℝ := 2 * (P₁.card : ℝ) + 2 * (P₁.card : ℝ) ^ 2 + 4 * W₁ * (P₁.card : ℝ)
  let M : ℝ := max 1 (max (C / W₁) (4 * (P₁.card : ℝ) / (W₁ * ε)))
  obtain ⟨L₄, hH₃L₄, hL₄⟩ := sum_coprime_unbounded hW H₃ hH₃ M
  refine ⟨L₄, fun H₄ hH₄ a ha => ?_⟩
  have hH₃₄ : H₃ ≤ H₄ := le_trans hH₃L₄ hH₄
  set M₂ := (Finset.Ioc H₃ H₄).filter (fun m => Nat.Coprime m W)
  set S := ∑ m ∈ M₂, 1 / (m : ℝ)
  have hS_ge : M ≤ S := hL₄ H₄ hH₄
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hS_ge)
  have hq_cop : ∀ q ∈ P₁, Nat.Coprime q W := by
    intro q hq
    have hf := Finset.mem_filter.mp hq
    have hlt : H₁ < q := (Finset.mem_Ioc.mp hf.1).1
    exact hf.2.coprime_iff_not_dvd.mpr fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  let ω : ℕ → ℝ := fun r => ∑ q ∈ P₁, if q ∣ r then (1 : ℝ) else 0
  -- Part 1: boundary shift error when exchanging dilated sums for divisor sums
  have hshift_swap : (∑ q ∈ P₁, ((∑ r ∈ M₂.filter (fun r => q ∣ r), (q : ℝ) * a r / (r : ℝ)) / S) / q) / W₁ =
      (∑ r ∈ M₂, (ω r / W₁) * a r / (r : ℝ)) / S := by
    have hinner : ∀ q ∈ P₁,
        ((∑ r ∈ M₂.filter (fun r => q ∣ r), (q : ℝ) * a r / (r : ℝ)) / S) / q =
        (∑ r ∈ M₂, (if q ∣ r then (1 : ℝ) else 0) * a r / (r : ℝ)) / S := by
      intro q hq
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hq).2.ne_zero
      rw [Finset.sum_filter]
      have hnum : (∑ r ∈ M₂, if q ∣ r then (q : ℝ) * a r / (r : ℝ) else 0) =
          (q : ℝ) * ∑ r ∈ M₂, (if q ∣ r then (1 : ℝ) else 0) * a r / (r : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
      rw [hnum]
      field_simp [hq0, hS_pos.ne']
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, Finset.sum_comm]
    have hnum : (∑ r ∈ M₂, ∑ q ∈ P₁, (if q ∣ r then (1 : ℝ) else 0) * a r / (r : ℝ)) / S / W₁ =
        (∑ r ∈ M₂, (ω r / W₁) * a r / (r : ℝ)) / S := by
      rw [div_right_comm, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hpull : ∑ q ∈ P₁, (if q ∣ r then (1 : ℝ) else 0) * a r / (r : ℝ) =
          ω r * a r / (r : ℝ) := by
        dsimp only [ω]
        rw [Finset.sum_mul, Finset.sum_div]
      rw [hpull]
      ring
    exact hnum
  have hpart1 : |(∑ q ∈ P₁, ((∑ m ∈ M₂, a (q * m) / (m : ℝ)) / S) / q) / W₁ -
      (∑ r ∈ M₂, (ω r / W₁) * a r / (r : ℝ)) / S| ≤ ε / 2 := by
    rw [← hshift_swap, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hW₁_pos,
      div_le_iff₀ hW₁_pos]
    calc |∑ q ∈ P₁, (((∑ m ∈ M₂, a (q * m) / (m : ℝ)) / S) / q -
            ((∑ r ∈ M₂.filter (fun r => q ∣ r), (q : ℝ) * a r / (r : ℝ)) / S) / q)|
        ≤ ∑ q ∈ P₁, |((∑ m ∈ M₂, a (q * m) / (m : ℝ)) / S) / q -
            ((∑ r ∈ M₂.filter (fun r => q ∣ r), (q : ℝ) * a r / (r : ℝ)) / S) / q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ P₁, 2 / S := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqp := (Finset.mem_filter.mp hq).2
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
          have hdiff : ((∑ m ∈ M₂, a (q * m) / (m : ℝ)) / S) / q -
              ((∑ r ∈ M₂.filter (fun r => q ∣ r), (q : ℝ) * a r / (r : ℝ)) / S) / q =
              (∑ m ∈ M₂, a (q * m) / (m : ℝ) -
                ∑ r ∈ M₂.filter (fun r => q ∣ r), (q : ℝ) * a r / (r : ℝ)) / (S * q) := by
            field_simp [hS_pos.ne', hq0.ne']
          rw [hdiff, abs_div, abs_of_pos (mul_pos hS_pos hq0)]
          have hb := dilated_sum_approx hqp.one_lt.le (hq_cop q hq) hH₃ hH₃₄ a ha
          calc |∑ m ∈ M₂, a (q * m) / (m : ℝ) -
                  ∑ r ∈ M₂.filter (fun r => q ∣ r), (q : ℝ) * a r / (r : ℝ)| / (S * q)
              ≤ (2 * (q : ℝ)) / (S * q) := div_le_div_of_nonneg_right hb (by positivity)
            _ = 2 / S := by field_simp [hq0.ne']
      _ = (P₁.card : ℝ) * (2 / S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ε / 2) * W₁ := by
          have hSM : 4 * (P₁.card : ℝ) / (W₁ * ε) ≤ S :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hS_ge
          have hmul : 4 * (P₁.card : ℝ) ≤ S * (W₁ * ε) := (div_le_iff₀ (by positivity)).mp hSM
          rw [mul_div_assoc', div_le_iff₀ hS_pos]
          linarith
  -- Part 2: Turán–Kubilius second moment and Cauchy–Schwarz
  have hdiag : ∑ q ∈ P₁, ∑ r ∈ M₂.filter (fun r => q ∣ r), 1 / (r : ℝ) ≤
      W₁ * S + 2 * (P₁.card : ℝ) := by
    calc ∑ q ∈ P₁, ∑ r ∈ M₂.filter (fun r => q ∣ r), 1 / (r : ℝ)
        ≤ ∑ q ∈ P₁, (S / (q : ℝ) + 2) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have h := mult_recip_approx (Finset.mem_filter.mp hq).2.one_lt.le (hq_cop q hq) hH₃ hH₃₄
          dsimp only at h
          linarith [(abs_le.mp h).2]
      _ = (∑ q ∈ P₁, S / (q : ℝ)) + ∑ _q ∈ P₁, (2 : ℝ) := Finset.sum_add_distrib
      _ = W₁ * S + 2 * (P₁.card : ℝ) := by
          have h1 : ∑ q ∈ P₁, S / (q : ℝ) = W₁ * S := by
            dsimp only [W₁]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [h1, Finset.sum_const, nsmul_eq_mul]
          ring
  have hdiag_lo : W₁ * S - 2 * (P₁.card : ℝ) ≤
      ∑ q ∈ P₁, ∑ r ∈ M₂.filter (fun r => q ∣ r), 1 / (r : ℝ) := by
    calc W₁ * S - 2 * (P₁.card : ℝ)
        = (∑ q ∈ P₁, S / (q : ℝ)) - ∑ _q ∈ P₁, (2 : ℝ) := by
          have h1 : ∑ q ∈ P₁, S / (q : ℝ) = W₁ * S := by
            dsimp only [W₁]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [h1, Finset.sum_const, nsmul_eq_mul]
          ring
      _ = ∑ q ∈ P₁, (S / (q : ℝ) - 2) := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ q ∈ P₁, ∑ r ∈ M₂.filter (fun r => q ∣ r), 1 / (r : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have h := mult_recip_approx (Finset.mem_filter.mp hq).2.one_lt.le (hq_cop q hq) hH₃ hH₃₄
          dsimp only at h
          linarith [(abs_le.mp h).1]
  have hoff : ∑ q₁ ∈ P₁, ∑ q₂ ∈ P₁.erase q₁,
      ∑ r ∈ M₂.filter (fun r => q₁ * q₂ ∣ r), 1 / (r : ℝ) ≤
      W₁ ^ 2 * S + 2 * (P₁.card : ℝ) ^ 2 := by
    calc ∑ q₁ ∈ P₁, ∑ q₂ ∈ P₁.erase q₁, ∑ r ∈ M₂.filter (fun r => q₁ * q₂ ∣ r), 1 / (r : ℝ)
        ≤ ∑ q₁ ∈ P₁, ∑ q₂ ∈ P₁.erase q₁, (S / ((q₁ * q₂ : ℕ) : ℝ) + 2) := by
          refine Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => ?_
          have hq₂P := Finset.mem_of_mem_erase hq₂
          have hp1 := (Finset.mem_filter.mp hq₁).2
          have hp2 := (Finset.mem_filter.mp hq₂P).2
          have h12 : 1 ≤ q₁ * q₂ := Nat.mul_pos hp1.pos hp2.pos
          have hcop12 : Nat.Coprime (q₁ * q₂) W := (hq_cop q₁ hq₁).mul_left (hq_cop q₂ hq₂P)
          have h := mult_recip_approx h12 hcop12 hH₃ hH₃₄
          dsimp only at h
          linarith [(abs_le.mp h).2]
      _ ≤ ∑ q₁ ∈ P₁, ∑ q₂ ∈ P₁, (S / ((q₁ * q₂ : ℕ) : ℝ) + 2) := by
          refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset q₁ P₁) fun _ _ _ => by positivity
      _ = W₁ ^ 2 * S + 2 * (P₁.card : ℝ) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h1 : ∑ q₁ ∈ P₁, ∑ q₂ ∈ P₁, S / ((q₁ * q₂ : ℕ) : ℝ) = W₁ ^ 2 * S := by
            have : ∀ q₁ q₂ : ℕ, S / ((q₁ * q₂ : ℕ) : ℝ) = (1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ)) * S := by
              intro q₁ q₂; push_cast; ring
            simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            dsimp only [W₁]
            ring
          rw [h1]
          ring
  have hsum_ω : ∑ r ∈ M₂, ω r / (r : ℝ) = ∑ q ∈ P₁, ∑ r ∈ M₂.filter (fun r => q ∣ r), 1 / (r : ℝ) := by
    simp_rw [ω, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  have hsum_ωsq : ∑ r ∈ M₂, ω r ^ 2 / (r : ℝ) =
      (∑ q ∈ P₁, ∑ r ∈ M₂.filter (fun r => q ∣ r), 1 / (r : ℝ)) +
      (∑ q₁ ∈ P₁, ∑ q₂ ∈ P₁.erase q₁, ∑ r ∈ M₂.filter (fun r => q₁ * q₂ ∣ r), 1 / (r : ℝ)) := by
    have hpt : ∀ r ∈ M₂, ω r ^ 2 / (r : ℝ) =
        (∑ q ∈ P₁, if q ∣ r then 1 / (r : ℝ) else 0) +
        (∑ q₁ ∈ P₁, ∑ q₂ ∈ P₁.erase q₁, if q₁ * q₂ ∣ r then 1 / (r : ℝ) else 0) := by
      intro r _
      have hsq : ω r ^ 2 = ∑ q₁ ∈ P₁, ∑ q₂ ∈ P₁,
          (if q₁ ∣ r then (1 : ℝ) else 0) * (if q₂ ∣ r then (1 : ℝ) else 0) := by
        dsimp only [ω]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.mul_sum ..
      rw [hsq, Finset.sum_div]
      simp_rw [Finset.sum_div]
      have hsplit_q : ∀ q₁ ∈ P₁,
          (∑ q₂ ∈ P₁, (if q₁ ∣ r then (1 : ℝ) else 0) * (if q₂ ∣ r then (1 : ℝ) else 0) / (r : ℝ)) =
          (if q₁ ∣ r then 1 / (r : ℝ) else 0) +
          (∑ q₂ ∈ P₁.erase q₁, if q₁ * q₂ ∣ r then 1 / (r : ℝ) else 0) := by
        intro q₁ hq₁
        rw [← Finset.add_sum_erase _ _ hq₁]
        congr 1
        · split_ifs <;> ring
        · refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
          have hne : q₂ ≠ q₁ := Finset.ne_of_mem_erase hq₂
          have hp1 := (Finset.mem_filter.mp hq₁).2
          have hp2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq₂)).2
          have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hp1 hp2).mpr hne.symm
          by_cases h1 : q₁ ∣ r <;> by_cases h2 : q₂ ∣ r
          · have hm : q₁ * q₂ ∣ r := hcop.mul_dvd_of_dvd_of_dvd h1 h2
            simp [h1, h2, hm]
          · have hnm : ¬ q₁ * q₂ ∣ r := fun hm => h2 (dvd_trans (dvd_mul_left q₂ q₁) hm)
            simp [h1, h2, hnm]
          · have hnm : ¬ q₁ * q₂ ∣ r := fun hm => h1 (dvd_trans (dvd_mul_right q₁ q₂) hm)
            simp [h1, h2, hnm]
          · have hnm : ¬ q₁ * q₂ ∣ r := fun hm => h1 (dvd_trans (dvd_mul_right q₁ q₂) hm)
            simp [h1, h2, hnm]
      rw [Finset.sum_congr rfl hsplit_q, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => (Finset.sum_filter _ _).symm
  have hvar : ∑ r ∈ M₂, (ω r - W₁) ^ 2 / (r : ℝ) ≤ 2 * W₁ * S := by
    have hexp : ∑ r ∈ M₂, (ω r - W₁) ^ 2 / (r : ℝ) =
        (∑ r ∈ M₂, ω r ^ 2 / (r : ℝ)) - 2 * W₁ * (∑ r ∈ M₂, ω r / (r : ℝ)) + W₁ ^ 2 * S := by
      have hpt : ∀ r ∈ M₂, (ω r - W₁) ^ 2 / (r : ℝ) =
          ω r ^ 2 / (r : ℝ) - 2 * W₁ * (ω r / (r : ℝ)) + W₁ ^ 2 * (1 / (r : ℝ)) := by
        intro r _; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hSC : C ≤ W₁ * S := by
      have h1 : C / W₁ ≤ S := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hS_ge
      have h2 := (div_le_iff₀ hW₁_pos).mp h1
      linarith
    rw [hexp, hsum_ωsq, hsum_ω]
    dsimp only [C] at hSC
    nlinarith [hdiag, hdiag_lo, hoff, hSC]
  have hcs : (∑ r ∈ M₂, |ω r - W₁| / (r : ℝ)) ^ 2 ≤ S * (2 * W₁ * S) := by
    have h1 : (∑ r ∈ M₂, |ω r - W₁| / (r : ℝ)) ^ 2 ≤
        S * ∑ r ∈ M₂, (ω r - W₁) ^ 2 / (r : ℝ) :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul M₂ (fun _ _ => by positivity)
        (fun _ _ => by positivity) fun r _ => by
          have : (|ω r - W₁| / (r : ℝ)) ^ 2 = (1 / (r : ℝ)) * ((ω r - W₁) ^ 2 / (r : ℝ)) := by
            rw [div_pow, sq_abs]; ring
          exact this.le
    exact h1.trans (mul_le_mul_of_nonneg_left hvar hS_pos.le)
  have hpart2 : |(∑ m ∈ M₂, a m / (m : ℝ)) / S -
      (∑ r ∈ M₂, (ω r / W₁) * a r / (r : ℝ)) / S| ≤ ε / 2 := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
    have hle1 : |∑ r ∈ M₂, (a r / (r : ℝ) - (ω r / W₁) * a r / (r : ℝ))| ≤
        (∑ r ∈ M₂, |ω r - W₁| / (r : ℝ)) / W₁ := by
      calc |∑ r ∈ M₂, (a r / (r : ℝ) - (ω r / W₁) * a r / (r : ℝ))|
          ≤ ∑ r ∈ M₂, |a r / (r : ℝ) - (ω r / W₁) * a r / (r : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ M₂, (|ω r - W₁| / (r : ℝ)) / W₁ := by
            refine Finset.sum_le_sum fun r _ => ?_
            have heq : a r / (r : ℝ) - (ω r / W₁) * a r / (r : ℝ) =
                a r * ((W₁ - ω r) / (r : ℝ)) / W₁ := by field_simp [hW₁_pos.ne']
            rw [heq, abs_div, abs_of_pos hW₁_pos, abs_mul, abs_div, Nat.abs_cast, abs_sub_comm]
            have h1 : |a r| * (|ω r - W₁| / (r : ℝ)) ≤ 1 * (|ω r - W₁| / (r : ℝ)) :=
              mul_le_mul_of_nonneg_right (ha r) (by positivity)
            rw [one_mul] at h1
            exact div_le_div_of_nonneg_right h1 hW₁_pos.le
        _ = (∑ r ∈ M₂, |ω r - W₁| / (r : ℝ)) / W₁ := (Finset.sum_div _ _ _).symm
    refine hle1.trans ?_
    rw [div_le_iff₀ hW₁_pos]
    have hsq_bound : (∑ r ∈ M₂, |ω r - W₁| / (r : ℝ)) ^ 2 ≤ (ε / 2 * S * W₁) ^ 2 := by
      have h16 : 16 ≤ W₁ * ε ^ 2 := (div_le_iff₀ (by positivity)).mp hW₁_eps
      have h2w : 2 * W₁ * S ^ 2 ≤ (ε / 2 * S * W₁) ^ 2 := by
        have hstep : 2 ≤ ε ^ 2 / 4 * W₁ := by linarith
        have hmul := mul_le_mul_of_nonneg_right hstep (show 0 ≤ W₁ * S ^ 2 by positivity)
        linarith
      linarith
    have hnn1 : 0 ≤ ∑ r ∈ M₂, |ω r - W₁| / (r : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ ε / 2 * S * W₁ := by positivity
    nlinarith
  have htri := abs_sub_le ((∑ m ∈ M₂, a m / (m : ℝ)) / S)
    ((∑ r ∈ M₂, (ω r / W₁) * a r / (r : ℝ)) / S)
    ((∑ q ∈ P₁, ((∑ m ∈ M₂, a (q * m) / (m : ℝ)) / S) / q) / W₁)
  rw [abs_sub_comm ((∑ r ∈ M₂, (ω r / W₁) * a r / (r : ℝ)) / S)] at htri
  linarith
