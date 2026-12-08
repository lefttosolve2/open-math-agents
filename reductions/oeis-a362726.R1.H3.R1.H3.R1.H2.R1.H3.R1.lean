import OMAReductions.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H3_R1
open OMA.S_oeis_a362726

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ ν : ZMod (p ^ 5),
    ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν →
    ∀ n : ℕ, 0 < n →
      2 * (((A208675 (p * n) : ℤ) : ZMod (p ^ 5)) - ((A208675 n : ℤ) : ZMod (p ^ 5))) =
        (p : ZMod (p ^ 5)) ^ 3 * (-ν * (∑ k ∈ Finset.range (n + 1), ((n.choose k * (n - 1).choose k * (n + k - 1).choose k : ℕ) : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) * (n : ZMod (p ^ 5)) * (3 * (n : ZMod (p ^ 5)) - k))) -
          2 * ν * (n : ZMod (p ^ 5)) ^ 2 * (∑ j ∈ Finset.range n, (((n - 1).choose j ^ 2 * (n + j).choose j : ℕ) : ZMod (p ^ 5))) +
          2 * (∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 * ∑ i ∈ (Finset.range l).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ 5))⁻¹)) *
            (n : ZMod (p ^ 5)) ^ 3 * (∑ j ∈ Finset.range n, (((n - 1).choose j ^ 2 * (n + j).choose j : ℕ) : ZMod (p ^ 5))))

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ ν : ZMod (p ^ 5),
    ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν →
    (p : ZMod (p ^ 5)) ^ 3 * (2 * (∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 * ∑ i ∈ (Finset.range l).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ 5))⁻¹)) - 3 * ν) = 0

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let h : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (g s + 2 * g (s - 1))
    let u : ℕ → ZMod (p ^ 3) := fun s => i s * c s
    let v : ℕ → ZMod (p ^ 3) := fun s => i s * (h g1 s - i s * c s)
    let S : (ℕ → ZMod (p ^ 3)) → (ℕ → ZMod (p ^ 3)) → ZMod (p ^ 3) := fun f g => ∑ t ∈ Finset.range (p - 1), f (t + 1) * g (p - 1 - t)
    (p : ZMod (p ^ 3)) * (∑ t ∈ Finset.range p, b t * b (p - 1 - t) - p + 10 * S (fun s => q s ^ 2 * b (s - 1)) u -
      5 * p * (S (fun s => q s ^ 2 * b (s - 1)) v + S (fun s => q s * (2 * b (s - 1) + q s * g1 (s - 1))) u)) = 0

theorem two_inv (p E : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (2 : ZMod (p ^ E)) * 2⁻¹ = 1 := by
  have hc : Nat.Coprime 2 (p ^ E) :=
    Nat.Coprime.pow_right E ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
  have := ZMod.coe_mul_inv_eq_one 2 hc
  exact_mod_cast this

theorem nu5 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ ν : ZMod (p ^ 5), ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν := by
  have h0 : ZMod.castHom (pow_dvd_pow p (by norm_num : 1 ≤ 5)) (ZMod (p ^ 1)) ((Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p) = 0 := by
    rw [OMA.SisterKappa.h2_map p hp 5 1 (by norm_num)]
    exact OMA.SisterKappa.h2_zero_gen p hp h5 (p ^ 1) (pow_one p)
  obtain ⟨ν, hν⟩ := OMA.SisterSeed.ker_mul p 5 1 hp (by norm_num) _ h0
  exact ⟨ν, by rw [← OMA.SisterKappa.hinvsq_def (p ^ 5) p, hν, pow_one]⟩

theorem down3 (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 5)) (hx : (p : ZMod (p ^ 5)) ^ 3 * x = 0) :
    (p : ZMod (p ^ 3)) * ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) x = 0 := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨z, hz⟩ := hx
  have hv : x.val = p ^ 2 * z := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3)
    rw [hz]; ring
  exact ⟨z, by rw [hv]; ring⟩

theorem kill53 (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 5)) (hx : ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) x = 0) :
    (p : ZMod (p ^ 5)) ^ 2 * x = 0 := by
  obtain ⟨y, hy⟩ := OMA.SisterSeed.ker_mul p 5 3 hp (by norm_num) x hx
  rw [hy]
  have h5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 5)
  linear_combination y * h5

theorem lift_p2 (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 5)) (z : ZMod (p ^ 3))
    (hx : ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) x = (p : ZMod (p ^ 3)) ^ 2 * z) : (p : ZMod (p ^ 5)) ^ 3 * x = 0 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h0 : ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) (x - (p : ZMod (p ^ 5)) ^ 2 * ((z.val : ℕ) : ZMod (p ^ 5))) = 0 := by
    simp only [map_sub, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val, hx, sub_self]
  obtain ⟨y, hy⟩ := OMA.SisterSeed.ker_mul p 5 3 hp (by norm_num) _ h0
  have h5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 5)
  linear_combination (p : ZMod (p ^ 5)) ^ 3 * hy + (((z.val : ℕ) : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) * y) * h5

theorem blift (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (m t : ℕ) (ht : t < p) :
    (p : ZMod (p ^ 5)) ^ 3 * ((((Classical.choose OMA.SisterRank1.bb_ex) (p * m + t) : ℤ) : ZMod (p ^ 5)) - (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 5)) *
      ((((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) * ((((Classical.choose OMA.SisterS2Lemmas.G1_ex p) t).val : ℕ) : ZMod (p ^ 5)))) = 0 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply lift_p2 p hp _ ((m : ZMod (p ^ 3)) ^ 2 * ((Classical.choose OMA.SisterS2Lemmas.bq_ex) p m * (Classical.choose OMA.SisterS2Lemmas.G2_ex) p t +
    (Classical.choose OMA.SisterS2Lemmas.bq_ex) p (m - 1) * (Classical.choose OMA.SisterS2Lemmas.Y_ex) p t))
  have hb := OMA.SisterS2Lemmas.b_law3 p m t hp (by omega) ht
  simp only [OMA.SisterS2Lemmas.bq_def] at hb ⊢
  simp only [map_sub, map_mul, map_add, map_intCast, map_natCast, ZMod.natCast_zmod_val]
  linear_combination hb

theorem law5 (hH1 : H1) (hH2 : H2) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν) (n : ℕ) :
    2 * (((A208675 (p * (n + 1)) : ℤ) : ZMod (p ^ 5)) - ((A208675 (n + 1) : ℤ) : ZMod (p ^ 5))) =
      (p : ZMod (p ^ 5)) ^ 3 * (ν * ((n + 1 : ℕ) : ZMod (p ^ 5)) ^ 3 * (((Classical.choose OMA.SisterRank1.bb_ex) n : ℤ) : ZMod (p ^ 5))) := by
  have h1 := hH1 p hp h7 ν hν (n + 1) (Nat.succ_pos n)
  have h2 := hH2 p hp h7 ν hν
  have hw := OMA.SisterH3d.wz3 (p ^ 5) n
  simp only [OMA.SisterKappa.XA_def, OMA.SisterKappa.ee_def, OMA.SisterKappa.tt_def, OMA.SisterKappa.kap_def] at hw
  rw [h1]
  linear_combination ((p : ZMod (p ^ 5)) ^ 3 * ν) * hw +
    (((n + 1 : ℕ) : ZMod (p ^ 5)) ^ 3 * ∑ j ∈ Finset.range (n + 1), (((n + 1 - 1).choose j ^ 2 * (n + 1 + j).choose j : ℕ) : ZMod (p ^ 5))) * h2

theorem kap_step (hH1 : H1) (hH2 : H2) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 5))
    (hν : ∑ l ∈ (Finset.range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 = (p : ZMod (p ^ 5)) * ν) (n : ℕ) (K : ℤ)
    (hK : (A208675 (p * (n + 1)) : ℤ) - A208675 (n + 1) = (p : ℤ) ^ 3 * K) :
    (p : ZMod (p ^ 3)) * (2 * (K : ZMod (p ^ 3)) - ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) ν * ((n + 1 : ℕ) : ZMod (p ^ 3)) ^ 3 * (((Classical.choose OMA.SisterRank1.bb_ex) n : ℤ) : ZMod (p ^ 3))) = 0 := by
  have hl := law5 hH1 hH2 p hp h7 ν hν n
  rw [← Int.cast_sub, hK] at hl
  push_cast at hl
  have h3 : (p : ZMod (p ^ 5)) ^ 3 * (2 * (K : ZMod (p ^ 5)) - ν * ((n : ZMod (p ^ 5)) + 1) ^ 3 * (((Classical.choose OMA.SisterRank1.bb_ex) n : ℤ) : ZMod (p ^ 5))) = 0 := by
    linear_combination hl
  have := down3 p hp _ h3
  simp only [map_mul, map_sub, map_intCast, map_natCast, map_pow, map_ofNat, map_add, map_one] at this
  push_cast
  exact this

theorem alg3 {R : Type*} [CommRing R] (P ν e0 H : R) (N M : ℕ) (q b g1 u v i κ μ : ℕ → R)
    (hκ : ∀ t, t < N → P * (2 * κ (t + 1) - ν * q (t + 1) ^ 3 * b (t + 1 - 1)) = 0)
    (hμ : ∀ t, t < N → P ^ 2 * (2 * μ (t + 1) - ν * q (t + 1) * (2 * b (t + 1 - 1) + q (t + 1) * g1 (t + 1 - 1))) = 0)
    (hi : ∀ t, t < N → q (t + 1) * i (t + 1) = 1)
    (hH : H = P * ν)
    (hD : P * (e0 - P + 10 * ∑ t ∈ Finset.range N, q (t + 1) ^ 2 * b (t + 1 - 1) * u (M - t) -
      5 * P * (∑ t ∈ Finset.range N, q (t + 1) ^ 2 * b (t + 1 - 1) * v (M - t) +
        ∑ t ∈ Finset.range N, q (t + 1) * (2 * b (t + 1 - 1) + q (t + 1) * g1 (t + 1 - 1)) * u (M - t))) = 0) :
    H * (e0 - P) + 20 * P * ∑ t ∈ Finset.range N, κ (t + 1) * i (t + 1) * u (M - t) -
      10 * P ^ 2 * (∑ t ∈ Finset.range N, κ (t + 1) * i (t + 1) * v (M - t) + ∑ t ∈ Finset.range N, μ (t + 1) * u (M - t)) = 0 := by
  have e1 : 20 * P * ∑ t ∈ Finset.range N, κ (t + 1) * i (t + 1) * u (M - t) =
      ν * (10 * P * ∑ t ∈ Finset.range N, q (t + 1) ^ 2 * b (t + 1 - 1) * u (M - t)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have h1 := hκ t (Finset.mem_range.mp ht)
    have h2 := hi t (Finset.mem_range.mp ht)
    linear_combination (10 * i (t + 1) * u (M - t)) * h1 + (10 * P * ν * q (t + 1) ^ 2 * b (t + 1 - 1) * u (M - t)) * h2
  have e2 : 10 * P ^ 2 * ∑ t ∈ Finset.range N, κ (t + 1) * i (t + 1) * v (M - t) =
      ν * (5 * P ^ 2 * ∑ t ∈ Finset.range N, q (t + 1) ^ 2 * b (t + 1 - 1) * v (M - t)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have h1 := hκ t (Finset.mem_range.mp ht)
    have h2 := hi t (Finset.mem_range.mp ht)
    linear_combination (5 * P * i (t + 1) * v (M - t)) * h1 + (5 * P ^ 2 * ν * q (t + 1) ^ 2 * b (t + 1 - 1) * v (M - t)) * h2
  have e3 : 10 * P ^ 2 * ∑ t ∈ Finset.range N, μ (t + 1) * u (M - t) =
      ν * (5 * P ^ 2 * ∑ t ∈ Finset.range N, q (t + 1) * (2 * b (t + 1 - 1) + q (t + 1) * g1 (t + 1 - 1)) * u (M - t)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have h3 := hμ t (Finset.mem_range.mp ht)
    linear_combination (5 * u (M - t)) * h3
  linear_combination (e0 - P) * hH + e1 - e2 - e3 + ν * hD

theorem main : H1 → H2 → H3 → OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro hH1 hH2 hH3
  unfold OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H3
  intro p hp h7 q B b g1 g2 hg1z hg1o _ _ hg1 _ i c h u v w S
  have h5 : 5 ≤ p := by omega
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ 5) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ν, hν⟩ := nu5 p hp h5
  obtain ⟨ν3, hν3⟩ : ∃ x : ZMod (p ^ 3), ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3)) ν = x := ⟨_, rfl⟩
  have hB : ∀ n, B n = (Classical.choose OMA.SisterRank1.bb_ex) n := fun n => (OMA.SisterRank1.bb_def n).symm
  have hbb : ∀ t, b t = (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 3)) := fun t => by
    rw [OMA.SisterRank1.bb_def]
  have hbb' : ∀ t, b (t + 1 - 1) = (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 3)) := fun t => by
    rw [Nat.add_sub_cancel]; exact hbb t
  have hG : ∀ n, g1 n = (Classical.choose OMA.SisterS2Lemmas.G1_ex p) n := by
    have key : ∀ n, g1 n = (Classical.choose OMA.SisterS2Lemmas.G1_ex p) n ∧ g1 (n + 1) = (Classical.choose OMA.SisterS2Lemmas.G1_ex p) (n + 1) := by
      intro n
      induction n with
      | zero =>
        exact ⟨by rw [hg1z, OMA.SisterS2Lemmas.G1_z],
          by rw [show (0 : ℕ) + 1 = 1 from rfl, hg1o, OMA.SisterS2Lemmas.G1_o]⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 from rfl, hg1 n, OMA.SisterS2Lemmas.G1_ss, ← ih.1, ← ih.2]
        simp only [OMA.SisterS2Lemmas.bq_def, hbb, q]
    exact fun n => (key n).1
  have cl1 : ∀ n : ℕ, (((A208675 (p * (n + 1)) : ℤ) - A208675 (n + 1) : ℤ) : ZMod (p ^ 3)) = 0 := by
    intro n
    have hm := congrArg (ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3))) (law5 hH1 hH2 p hp h7 ν hν n)
    simp only [map_mul, map_sub, map_intCast, map_natCast, map_pow, map_ofNat] at hm
    have h3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 3)
    rw [h3, zero_mul] at hm
    rw [Int.cast_sub]
    linear_combination (2 : ZMod (p ^ 3))⁻¹ * hm -
      (((A208675 (p * (n + 1)) : ℤ) : ZMod (p ^ 3)) - ((A208675 (n + 1) : ℤ) : ZMod (p ^ 3))) * two_inv p 3 hp h7
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℤ, ∀ k, ¬ p ∣ k → (A208675 (p * k) : ℤ) - A208675 k = (p : ℤ) ^ 3 * κ k := by
    refine ⟨fun k => ((A208675 (p * k) : ℤ) - A208675 k) / (p : ℤ) ^ 3, fun k hk => ?_⟩
    have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero p)
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 3)).mp (cl1 n)
    push_cast at hd
    exact (Int.mul_ediv_cancel' hd).symm
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → ℤ, ∀ s, μ s = ((ν3 * 2⁻¹ * (s : ZMod (p ^ 3)) *
      (2 * (((Classical.choose OMA.SisterRank1.bb_ex) (s - 1) : ℤ) : ZMod (p ^ 3)) + (s : ZMod (p ^ 3)) * (Classical.choose OMA.SisterS2Lemmas.G1_ex p) (s - 1))).val : ℤ) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨κ, μ, hκ, ?_, ?_⟩
  · intro s hs1 hsp m
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have L1 := law5 hH1 hH2 p hp h7 ν hν (p * m + t)
    have L2 := law5 hH1 hH2 p hp h7 ν hν t
    have BL := blift p hp h7 m t (by omega)
    have MU : (p : ZMod (p ^ 5)) ^ 2 * (2 * ((μ (t + 1) : ℤ) : ZMod (p ^ 5)) - ν * ((t + 1 : ℕ) : ZMod (p ^ 5)) *
        (2 * (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 5)) + ((t + 1 : ℕ) : ZMod (p ^ 5)) * ((((Classical.choose OMA.SisterS2Lemmas.G1_ex p) t).val : ℕ) : ZMod (p ^ 5)))) = 0 := by
      apply kill53 p hp
      simp only [map_sub, map_mul, map_add, map_ofNat, map_intCast, map_natCast, ZMod.natCast_zmod_val, hν3]
      rw [hμ (t + 1)]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Nat.add_sub_cancel]
      linear_combination (ν3 * ((t + 1 : ℕ) : ZMod (p ^ 3)) * (2 * (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 3)) +
        ((t + 1 : ℕ) : ZMod (p ^ 3)) * (Classical.choose OMA.SisterS2Lemmas.G1_ex p) t)) * two_inv p 3 hp h7
    have Z5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 5)
    have h2u := two_inv p 5 hp h7
    rw [hB m, show (p : ℤ) ^ 5 = ((p ^ 5 : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [show p * m + (t + 1) = p * m + t + 1 from rfl]
    generalize ((((Classical.choose OMA.SisterS2Lemmas.G1_ex p) t).val : ℕ) : ZMod (p ^ 5)) = Γ at BL MU
    push_cast at L1 L2 BL MU ⊢
    apply (isUnit_iff_exists_inv.mpr ⟨_, h2u⟩ : IsUnit (2 : ZMod (p ^ 5))).mul_left_cancel
    rw [mul_zero]
    linear_combination ((t : ZMod (p ^ 5)) + 1) * L1 -
      ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) + (t : ZMod (p ^ 5)) + 1) * (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 5)) * L2 +
      ((t : ZMod (p ^ 5)) + 1) * ν * ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) + (t : ZMod (p ^ 5)) + 1) ^ 3 * BL -
      (p : ZMod (p ^ 5)) ^ 2 * (m : ZMod (p ^ 5)) * (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 5)) * ((t : ZMod (p ^ 5)) + 1) *
        ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) + (t : ZMod (p ^ 5)) + 1) * MU +
      (ν * ((t : ZMod (p ^ 5)) + 1) * (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 5)) * (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 5)) *
          ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) + (t : ZMod (p ^ 5)) + 1) * (m : ZMod (p ^ 5)) ^ 2 +
        (m : ZMod (p ^ 5)) * (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 5)) * ((t : ZMod (p ^ 5)) + 1) *
          ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) + (t : ZMod (p ^ 5)) + 1) * ν * Γ *
          ((p : ZMod (p ^ 5)) * (m : ZMod (p ^ 5)) ^ 2 + 2 * (m : ZMod (p ^ 5)) * ((t : ZMod (p ^ 5)) + 1))) * Z5
  · have hF : (Finset.range p).filter (fun l => ¬ p ∣ l) = Finset.Ico 1 p := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.pos_of_ne_zero (by rintro rfl; exact h2 (dvd_zero p)), h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, Nat.not_dvd_of_pos_of_lt h1 h2⟩
    have hH : ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 = (p : ZMod (p ^ 3)) * ν3 := by
      rw [← hF, ← hν3]
      have hm := congrArg (ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 5)) (ZMod (p ^ 3))) hν
      rw [map_sum, map_mul, map_natCast] at hm
      rw [← hm]
      apply Finset.sum_congr rfl
      intro l hl
      rw [map_pow, OMA.SisterSeed.cast_inv p 5 3 l hp (by norm_num) (Finset.mem_filter.mp hl).2]
    have hκ3 : ∀ t, t < p - 1 → (p : ZMod (p ^ 3)) * (2 * ((κ (t + 1) : ℤ) : ZMod (p ^ 3)) -
        ν3 * ((t + 1 : ℕ) : ZMod (p ^ 3)) ^ 3 * b (t + 1 - 1)) = 0 := by
      intro t ht
      rw [hbb' t, ← hν3]
      exact kap_step hH1 hH2 p hp h7 ν hν t (κ (t + 1))
        (hκ (t + 1) (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos t) (by omega)))
    have hμ3 : ∀ t, t < p - 1 → (p : ZMod (p ^ 3)) ^ 2 * (2 * ((μ (t + 1) : ℤ) : ZMod (p ^ 3)) -
        ν3 * ((t + 1 : ℕ) : ZMod (p ^ 3)) * (2 * b (t + 1 - 1) + ((t + 1 : ℕ) : ZMod (p ^ 3)) * g1 (t + 1 - 1))) = 0 := by
      intro t _
      rw [hbb' t, hμ (t + 1), Nat.add_sub_cancel, hG]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      linear_combination ((p : ZMod (p ^ 3)) ^ 2 * ν3 * ((t + 1 : ℕ) : ZMod (p ^ 3)) *
        (2 * (((Classical.choose OMA.SisterRank1.bb_ex) t : ℤ) : ZMod (p ^ 3)) + ((t + 1 : ℕ) : ZMod (p ^ 3)) * (Classical.choose OMA.SisterS2Lemmas.G1_ex p) t)) * two_inv p 3 hp h7
    have hi3 : ∀ t, t < p - 1 → ((t + 1 : ℕ) : ZMod (p ^ 3)) * ((t + 1 : ℕ) : ZMod (p ^ 3))⁻¹ = 1 := fun t ht =>
      OMA.SisterS2Lemmas.unit_inv p (t + 1) hp (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos t) (by omega))
    have hD := hH3 p hp h7 g1 hg1z hg1o hg1
    exact alg3 (p : ZMod (p ^ 3)) ν3 _ _ (p - 1) (p - 1) (fun s => ((s : ℕ) : ZMod (p ^ 3))) b g1 u v
      (fun s => ((s : ℕ) : ZMod (p ^ 3))⁻¹) (fun s => ((κ s : ℤ) : ZMod (p ^ 3))) (fun s => ((μ s : ℤ) : ZMod (p ^ 3)))
      hκ3 hμ3 hi3 hH hD

end OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H3_R1
