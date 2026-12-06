import FormalConjectures.ErdosProblems.«878»

namespace OMA.E878
open Finset Real Filter

def M (p : ℕ) : ℕ := 4 * (Nat.log 2 p + 1)

lemma contrib (p K x : ℕ) (hp : p.Prime) (h1 : 2 * p ^ K ≤ x) (h2 : x ≤ 4 * p ^ K) (h16 : 16 * p ≤ x) :
    (x : ℝ) / (16 * p) ≤ ∑ n ∈ (Ico 1 x).filter (p ∣ ·), ((p ^ Nat.log p n : ℕ) : ℝ) / n := by
  set T := (Ioc (p ^ K) (x - 1)).filter (p ∣ ·)
  have hp2 := hp.two_le
  have hpK : 1 ≤ p ^ K := Nat.one_le_pow _ _ (by omega)
  have hsub : T ⊆ (Ico 1 x).filter (p ∣ ·) := fun n hn => by simp only [T, mem_filter, mem_Ioc, mem_Ico] at hn ⊢; exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have hterm : ∀ n ∈ T, (1 : ℝ) / 4 ≤ ((p ^ Nat.log p n : ℕ) : ℝ) / n := fun n hn => by
    simp only [T, mem_filter, mem_Ioc] at hn
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ p) (Nat.le_log_of_pow_le (by omega) (by omega) : K ≤ Nat.log p n)
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)]
    have : (n : ℝ) ≤ x := by exact_mod_cast (by omega : n ≤ x)
    have : (x : ℝ) ≤ 4 * p ^ K := by exact_mod_cast h2
    have : ((p ^ K : ℕ) : ℝ) ≤ ((p ^ Nat.log p n : ℕ) : ℝ) := by exact_mod_cast hpow
    push_cast at *; linarith
  have hsumT : (T.card : ℝ) / 4 ≤ ∑ n ∈ T, ((p ^ Nat.log p n : ℕ) : ℝ) / n := by
    have := sum_le_sum hterm; simp only [sum_const, nsmul_eq_mul] at this; linarith
  have hmono : ∑ n ∈ T, ((p ^ Nat.log p n : ℕ) : ℝ) / n ≤ ∑ n ∈ (Ico 1 x).filter (p ∣ ·), ((p ^ Nat.log p n : ℕ) : ℝ) / n :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hcard : (((x - 1 : ℕ) : ℝ) - p ^ K) / p - 1 ≤ (T.card : ℝ) := by
    have hdisj : Disjoint ((Ioc 0 (p ^ K)).filter (p ∣ ·)) T := disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
    have hu : ((Ioc 0 (x - 1)).filter (p ∣ ·)).card = ((Ioc 0 (p ^ K)).filter (p ∣ ·)).card + T.card := by
      rw [← card_union_of_disjoint hdisj, ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (by omega)]
    rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hu
    have k1 := Nat.div_add_mod (x - 1) p; have k2 := Nat.div_add_mod (p ^ K) p
    have k3 := Nat.mod_lt (p ^ K) (by omega : 0 < p); have k4 := Nat.mod_lt (x - 1) (by omega : 0 < p)
    have hle := Nat.div_le_div_right (c := p) (by omega : p ^ K ≤ x - 1)
    have hnat : x - 1 ≤ T.card * p + p ^ K + p := by
      have : T.card = (x - 1) / p - p ^ K / p := by omega
      rw [this, Nat.sub_mul]
      have := Nat.mul_comm p ((x - 1) / p); have := Nat.mul_comm p (p ^ K / p)
      have := Nat.mul_le_mul_right p hle; omega
    have hc : ((x - 1 : ℕ) : ℝ) ≤ (T.card : ℝ) * p + ((p ^ K : ℕ) : ℝ) + p := by exact_mod_cast hnat
    push_cast at hc; rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast (by omega : 0 < p) : (0 : ℝ) < p)]; linarith
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hcard
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have h1R : 2 * ((p ^ K : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  have h16R : 16 * (p : ℝ) ≤ x := by exact_mod_cast h16
  have key : (x : ℝ) / (4 * p) ≤ (T.card : ℝ) := hcard.trans' <| by
    rw [div_le_iff₀ (by positivity), sub_mul, div_mul_eq_mul_div, mul_div_assoc,
      show (4 * (p : ℝ)) / p = 4 by field_simp]; push_cast at h1R; nlinarith
  rw [show (x : ℝ) / (16 * p) = (x / (4 * p)) / 4 by field_simp; ring]; linarith

lemma approx (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ ∏ p ∈ S, M p ∧ ∀ p ∈ S, ∃ K : ℕ,
      p ^ (4 * K) < 2 * 2 ^ (4 * j) ∧ 2 ^ (4 * j) < 2 * p ^ (4 * K) := by
  classical
  set N := ∏ p ∈ S, M p
  let α : ℕ → ℝ := fun p => log 2 / log p
  let θ : ℕ → ℕ → ℝ := fun j p => Int.fract ((j : ℝ) * α p)
  let F : ℕ → (S → ℕ) := fun j p => ⌊(M p : ℝ) * θ j p⌋₊
  let T : Finset (S → ℕ) := Fintype.piFinset fun p : S => range (M p)
  have hT : T.card = N := by simp only [T, Fintype.card_piFinset, card_range]; exact prod_coe_sort S M
  have hmaps : ∀ j ∈ range (N + 1), F j ∈ T := fun j _ => by
    simp only [T, Fintype.mem_piFinset, mem_range, F]; intro p
    have := Int.fract_lt_one ((j : ℝ) * α p); have := Int.fract_nonneg ((j : ℝ) * α p)
    have hMp : (0 : ℝ) < M p := by exact_mod_cast (by unfold M; omega : 0 < M p)
    rw [Nat.floor_lt (by positivity)]; nlinarith
  obtain ⟨j1, hj1, j2, hj2, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by rw [hT, card_range]; omega) hmaps
  have go : ∀ a b, a ∈ range (N + 1) → b ∈ range (N + 1) → a < b → F a = F b →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ ∀ p ∈ S, ∃ K : ℕ, p ^ (4 * K) < 2 * 2 ^ (4 * j) ∧ 2 ^ (4 * j) < 2 * p ^ (4 * K) := by
    intro a b ha hb hab hF
    refine ⟨b - a, by omega, by simp at ha hb; omega, fun p hp => ?_⟩
    have hp2 := hS p hp
    have hpR : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    have hlogp : 0 < log p := log_pos hpR
    have hα : 0 < α p := div_pos (log_pos (by norm_num)) hlogp
    have hMp : (0 : ℝ) < M p := by exact_mod_cast (by unfold M; omega : 0 < M p)
    have hbin := congrFun hF ⟨p, hp⟩; simp only [F] at hbin
    set u := (M p : ℝ) * θ a p; set v := (M p : ℝ) * θ b p
    have h1 := Nat.floor_le (mul_nonneg hMp.le (Int.fract_nonneg _) : 0 ≤ u)
    have h2 := Nat.lt_floor_add_one u
    have h3 := Nat.floor_le (mul_nonneg hMp.le (Int.fract_nonneg _) : 0 ≤ v)
    have h4 := Nat.lt_floor_add_one v
    rw [hbin] at h1 h2
    have huv : |θ b p - θ a p| < 1 / M p := by
      rw [abs_lt]; have : (1 : ℝ) / M p * M p = 1 := by field_simp
      exact ⟨by rw [neg_lt, ← sub_neg, ← mul_lt_mul_iff_of_pos_right hMp]; nlinarith,
        by rw [← mul_lt_mul_iff_of_pos_right hMp]; nlinarith⟩
    set Kz : ℤ := ⌊(b : ℝ) * α p⌋ - ⌊(a : ℝ) * α p⌋
    have hK0 : 0 ≤ Kz := sub_nonneg.mpr (Int.floor_mono (by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab.le
      nlinarith))
    refine ⟨Kz.toNat, ?_⟩
    have hKR : ((Kz.toNat : ℕ) : ℝ) = (Kz : ℝ) := by rw [show ((Kz.toNat : ℕ) : ℝ) = ((Kz.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg hK0]
    have hdiff : ((b - a : ℕ) : ℝ) * α p - Kz = θ b p - θ a p := by
      have := Int.floor_add_fract ((b : ℝ) * α p); have := Int.floor_add_fract ((a : ℝ) * α p)
      rw [Nat.cast_sub hab.le]; dsimp [Kz, θ]; push_cast; linarith
    have hldM : log p / M p < log 2 / 4 := by
      have hl : log p < (Nat.log 2 p + 1 : ℕ) * log 2 := by
        rw [← log_pow]; exact log_lt_log (by linarith) (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p)
      rw [show ((M p : ℕ) : ℝ) = 4 * ((Nat.log 2 p + 1 : ℕ) : ℝ) by unfold M; push_cast; ring, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [log_pos (by norm_num : (1 : ℝ) < 2)]
    have hbound : |((b - a : ℕ) : ℝ) * log 2 - (Kz.toNat : ℕ) * log p| < log 2 / 4 := by
      rw [show ((b - a : ℕ) : ℝ) * log 2 - (Kz.toNat : ℕ) * log p = log p * (((b - a : ℕ) : ℝ) * α p - Kz) by rw [hKR]; simp only [α]; field_simp,
        abs_mul, abs_of_pos hlogp, hdiff]
      exact (mul_lt_mul_of_pos_left huv hlogp).trans_eq (by ring) |>.trans hldM
    rw [abs_lt] at hbound; set J := b - a; set K := Kz.toNat
    have hppos : (0 : ℝ) < p := by linarith
    have l1 : log ((p : ℝ) ^ (4 * K)) = 4 * (K * log p) := by rw [log_pow]; push_cast; ring
    have l2 : log ((2 : ℝ) ^ (4 * J)) = 4 * (J * log 2) := by rw [log_pow]; push_cast; ring
    have hlt1 : (p : ℝ) ^ (4 * K) < 2 * (2 : ℝ) ^ (4 * J) :=
      (log_lt_log_iff (by positivity) (by positivity)).1 (by rw [log_mul (by norm_num) (by positivity), l1, l2]; linarith)
    have hlt2 : (2 : ℝ) ^ (4 * J) < 2 * (p : ℝ) ^ (4 * K) :=
      (log_lt_log_iff (by positivity) (by positivity)).1 (by rw [log_mul (by norm_num) (by positivity), l1, l2]; linarith)
    exact ⟨by exact_mod_cast hlt1, by exact_mod_cast hlt2⟩
  rcases lt_or_gt_of_ne hne with h | h; exact go j1 j2 hj1 hj2 h heq; exact go j2 j1 hj2 hj1 h heq.symm

lemma mertens : ∃ k0 : ℕ, 18 ≤ k0 ∧ ∀ z : ℕ, 4 ^ k0 ≤ z →
    (log (log z) - 2 - log k0) / 8 ≤ ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p := by
  have hl4 : (1 : ℝ) < log 4 := by
    have : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    linarith [log_two_gt_d9]
  have hev := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).eventually (Chebyshev.eventually_primeCounting_le (ε := 0.1) (by norm_num))
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 18))
  have hblock : ∀ k ≥ k1 + 18, (4 : ℝ) ^ k / (2 * k) ≤ (Nat.primeCounting (4 ^ (k + 1)) : ℝ) - Nat.primeCounting (4 ^ k) := fun k hk => by
    have hk' := (hk1 k (by omega)).1
    have hk18 : (18 : ℝ) ≤ k := by exact_mod_cast (by omega : 18 ≤ k)
    set Q : ℝ := (4 : ℝ) ^ k
    rw [show ⌊(4 : ℝ) ^ k⌋₊ = 4 ^ k by rw [show (4 : ℝ) ^ k = ((4 ^ k : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast],
      show log Q = k * log 4 by rw [log_pow]] at hk'
    set A : ℝ := (Nat.primeCounting (4 ^ (k + 1)) : ℝ); set B : ℝ := (Nat.primeCounting (4 ^ k) : ℝ)
    have hB : k * B ≤ 1.1 * Q := by
      rw [le_div_iff₀ (by positivity)] at hk'
      have : (log 4 + 0.1) * Q ≤ 1.1 * Q * log 4 := by
        have : 0 ≤ Q := by positivity
        nlinarith
      exact le_of_mul_le_mul_right (by linarith : k * B * log 4 ≤ 1.1 * Q * log 4) (by linarith)
    have hA : (k + 1) * A ≥ 2 * Q - 2 * (k + 1) := by
      have h := Chebyshev.pi_ge (4 ^ (k + 1)); set n : ℕ := 4 ^ (k + 1)
      have hnR : (n : ℝ) = 4 * Q := by dsimp [n, Q]; push_cast; ring
      have hn2 : (2 : ℝ) ≤ n := by rw [hnR]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := k)]
      have hlogn : log (n : ℝ) = (k + 1) * (2 * log 2) := by
        rw [hnR, show 4 * Q = 4 ^ (k + 1) by dsimp [Q]; ring, log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
      have hlogn1 : log ((n : ℝ) + 1) ≤ 2 * log n := by
        have := log_le_log (by linarith) (by nlinarith : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2); rw [log_pow] at this; push_cast at this; linarith
      have hl2 : 0 < log 2 := log_pos (by norm_num)
      rw [div_le_iff₀ (by rw [hlogn]; positivity)] at h
      have hAn : (n.primeCounting : ℝ) = A := rfl
      rw [hlogn, hnR, hAn] at h; rw [hlogn, hnR] at hlogn1
      exact le_of_mul_le_mul_right (by nlinarith : (k + 1) * A * (2 * log 2) ≥ (2 * Q - 2 * (k + 1)) * (2 * log 2)) (by positivity)
    have hQk : 7 * ((k : ℝ) + 1) ≤ Q := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 8 ≤ 2 ^ k := (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 7 * (k + 1) ≤ 4 ^ k := by
        have : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
        nlinarith
      have : ((7 * (k + 1) : ℕ) : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at this; linarith
    rw [div_le_iff₀ (by positivity)]
    have h0 : 0 ≤ Q := by positivity
    have hmul : Q * (k + 1) ≤ (A - B) * (2 * k) * (k + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 2 * k)
      have h2 := mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ 2 * (k + 1))
      have h3 := mul_le_mul_of_nonneg_left hQk (by linarith : (0 : ℝ) ≤ k)
      linarith [mul_le_mul_of_nonneg_right hk18 h0]
    exact le_of_mul_le_mul_right hmul (by linarith)
  let k0 := k1 + 18
  have hpow : ∀ m ≥ k0, (log m - log k0) / 8 ≤ ∑ p ∈ Nat.primesLE (4 ^ m), (1 : ℝ) / p := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => simp only [sub_self, zero_div]; exact sum_nonneg fun _ _ => by positivity
    | succ m hm ih =>
      have hsub : Nat.primesLE (4 ^ m) ⊆ Nat.primesLE (4 ^ (m + 1)) := Nat.primesLE_mono (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [← sum_sdiff hsub]
      set D := Nat.primesLE (4 ^ (m + 1)) \ Nat.primesLE (4 ^ m)
      have hcard : (D.card : ℝ) = (Nat.primeCounting (4 ^ (m + 1)) : ℝ) - Nat.primeCounting (4 ^ m) := by
        rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
      have hsum : (D.card : ℝ) * (1 / 4 ^ (m + 1)) ≤ ∑ p ∈ D, (1 : ℝ) / p := by
        have := sum_le_sum (s := D) fun p hp => by
          have hp' := Nat.mem_primesLE.1 (mem_sdiff.1 hp).1
          exact one_div_le_one_div_of_le (by exact_mod_cast hp'.2.pos : (0 : ℝ) < p) (by exact_mod_cast hp'.1 : (p : ℝ) ≤ 4 ^ (m + 1))
        simpa [sum_const, nsmul_eq_mul] using this
      rw [hcard] at hsum
      have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hstep : 1 / (8 * (m : ℝ)) ≤ (4 : ℝ) ^ m / (2 * m) * (1 / 4 ^ (m + 1)) := by
        rw [pow_succ]
        have : (0 : ℝ) < 4 ^ m := by positivity
        field_simp; ring_nf; linarith
      have := mul_le_mul_of_nonneg_right (hblock m hm) (by positivity : (0 : ℝ) ≤ 1 / 4 ^ (m + 1))
      have hlog : log ((m + 1 : ℕ) : ℝ) - log m ≤ 1 / m := by
        rw [← log_div (by positivity) hmR.ne']
        exact (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq (by push_cast; field_simp; ring))
      have : 1 / (8 * (m : ℝ)) = (1 / m) / 8 := by ring
      linarith
  refine ⟨k0, by omega, fun z hz => ?_⟩
  set m := Nat.log 4 z
  have hm : k0 ≤ m := Nat.le_log_of_pow_le (by norm_num) hz
  have h4m : 4 ^ m ≤ z := Nat.pow_log_le_self 4 (by have := Nat.one_le_pow k0 4 (by norm_num); omega)
  have hmR : (18 : ℝ) ≤ m := by exact_mod_cast (by omega : 18 ≤ m)
  have hzR : (2 : ℝ) ≤ z := by have := (Nat.pow_le_pow_right (by norm_num) (by omega : 18 ≤ k0)).trans hz; exact_mod_cast (by omega : 2 ≤ z)
  have hlz : 0 < log (z : ℝ) := log_pos (by linarith)
  have hlz' : log (z : ℝ) < (m + 1) * log 4 := by
    have := log_lt_log (by linarith) (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) z : (z : ℝ) < (4 : ℝ) ^ (m + 1))
    rw [log_pow] at this; push_cast at this; linarith
  have hll : log (log (z : ℝ)) ≤ log m + 2 := by
    have h1 := log_le_log hlz hlz'.le; rw [log_mul (by positivity) (by positivity)] at h1
    have a1 := log_le_log (by positivity : (0 : ℝ) < m + 1) (by linarith : (m : ℝ) + 1 ≤ 2 * m); rw [log_mul (by norm_num) (by positivity)] at a1
    have a2 := log_le_sub_one_of_pos (by linarith : 0 < log 4)
    have a4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    linarith [log_two_lt_d9]
  have hmono : ∑ p ∈ Nat.primesLE (4 ^ m), (1 : ℝ) / p ≤ ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p :=
    sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono h4m) fun _ _ _ => by positivity
  linarith [hpow m hm]

theorem main : type_of% @Erdos878.erdos_878.variants.H_lower_quadruple_log_infinitely_often := by
  obtain ⟨k0, hk0, hmert⟩ := mertens
  set C1 : ℝ := 18 + log k0
  refine ⟨1 / 256, by norm_num, frequently_atTop.mpr fun X0 => ?_⟩
  set z0 : ℕ := ⌈exp (exp (2 * C1 + 2))⌉₊
  set z : ℕ := max X0 (max (4 ^ k0) (max (2 ^ 20) z0))
  have hzX : X0 ≤ z := le_max_left _ _
  have hz4 : 4 ^ k0 ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have hz20 : 2 ^ 20 ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hz0 : z0 ≤ z := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set y := 16 * z
  set S := (Nat.primesLE y).filter (5 ≤ ·)
  obtain ⟨j, hj1, hjN, hjK⟩ := approx S fun p hp => by have := (mem_filter.1 hp).2; omega
  set x := 3 * 2 ^ j
  have pow4 : ∀ {p K}, p ^ (4 * K) < 2 * 2 ^ (4 * j) → 2 ^ (4 * j) < 2 * p ^ (4 * K) → 2 * p ^ K < x ∧ x < 4 * p ^ K := fun {p K} h1 h2 =>
    ⟨lt_of_pow_lt_pow_left₀ 4 (by positivity) (by rw [show (2 * p ^ K) ^ 4 = 16 * p ^ (4 * K) by ring, show x ^ 4 = 81 * 2 ^ (4 * j) by dsimp [x]; ring]; omega),
     lt_of_pow_lt_pow_left₀ 4 (by positivity) (by rw [show (4 * p ^ K) ^ 4 = 256 * p ^ (4 * K) by ring, show x ^ 4 = 81 * 2 ^ (4 * j) by dsimp [x]; ring]; omega)⟩
  obtain ⟨q, hq, hqlo, hqhi⟩ := Nat.exists_prime_lt_and_le_two_mul (y / 2) (by omega)
  obtain ⟨Kq, hKq1, hKq2⟩ := hjK q (mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨by omega, hq⟩, by omega⟩)
  have hxq := pow4 hKq1 hKq2
  have hKq : 1 ≤ Kq := by_contra fun h => by
    have : Kq = 0 := by omega
    rw [this] at hKq2; have : 2 ≤ 2 ^ (4 * j) := (Nat.le_self_pow (by omega) 2).trans' (by norm_num); simp at hKq2; omega
  have hqK : q ≤ q ^ Kq := Nat.le_self_pow (by omega) q
  have hxy : y < x := by omega
  refine ⟨x, by omega, ?_⟩
  set S' := (Nat.primesLE z).filter (5 ≤ ·)
  have hS'S : S' ⊆ S := fun p hp => by simp only [S', S, mem_filter, Nat.mem_primesLE] at hp ⊢; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hH1 : ∑ p ∈ S', ∑ n ∈ (Ico 1 x).filter (p ∣ ·), ((p ^ Nat.log p n : ℕ) : ℝ) / n ≤ Erdos878.H x := by
    unfold Erdos878.H Erdos878.f; push_cast; simp_rw [sum_div]
    calc _ = ∑ n ∈ Ico 1 x, ∑ p ∈ S'.filter (· ∣ n), ((p : ℝ) ^ Nat.log p n) / n := by simp_rw [sum_filter]; rw [sum_comm]
      _ ≤ _ := sum_le_sum fun n hn => sum_le_sum_of_subset_of_nonneg (fun p hp =>
          Nat.mem_primeFactors.2 ⟨(Nat.mem_primesLE.1 (mem_filter.1 (mem_filter.1 hp).1).1).2, (mem_filter.1 hp).2, by have := (mem_Ico.1 hn).1; omega⟩)
          fun _ _ _ => by positivity
  have hH2 : (x : ℝ) / 16 * ∑ p ∈ S', (1 : ℝ) / p ≤ Erdos878.H x := by
    refine le_trans ?_ ((sum_le_sum fun p hp => by
      obtain ⟨K, hK1, hK2⟩ := hjK p (hS'S hp); have hb := pow4 hK1 hK2; have hpz := Nat.mem_primesLE.1 (mem_filter.1 hp).1
      exact contrib p K x hpz.2 hb.1.le hb.2.le (by omega)).trans hH1)
    rw [mul_sum]; exact sum_le_sum fun p _ => le_of_eq (by ring)
  have hsP : (∑ p ∈ Nat.primesLE z, (1 : ℝ) / p) - 2 ≤ ∑ p ∈ S', (1 : ℝ) / p := by
    have hsub : Nat.primesLE z ⊆ S' ∪ {2, 3, 4} := fun p hp => by
      rw [mem_union, mem_filter]; by_cases h5 : 5 ≤ p
      · exact Or.inl ⟨hp, h5⟩
      · right; have := (Nat.mem_primesLE.1 hp).2.two_le; simp; omega
    have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity) (f := fun p : ℕ => (1 : ℝ) / p)
    have h2 := sum_union_inter (s₁ := S') (s₂ := {2, 3, 4}) (f := fun p : ℕ => (1 : ℝ) / p)
    have h4 : 0 ≤ ∑ p ∈ S' ∩ {2, 3, 4}, (1 : ℝ) / (p : ℝ) := sum_nonneg fun _ _ => by positivity
    have h3 : ∑ p ∈ ({2, 3, 4} : Finset ℕ), (1 : ℝ) / (p : ℝ) ≤ 2 := by norm_num
    linarith
  have hN : ∏ p ∈ S, M p ≤ y ^ y := by
    have h4L : ∀ L ≥ 5, 4 * (L + 1) ≤ 2 ^ L := fun L hL => by
      induction L, hL using Nat.le_induction with | base => norm_num | succ L _ ih => rw [pow_succ]; omega
    have h1 : ∏ p ∈ S, M p ≤ y ^ S.card := prod_le_pow_card S M y fun p hp => by
      have hpS := mem_filter.1 hp; have hpy := (Nat.mem_primesLE.1 hpS.1).1
      have hL := Nat.log_mono_right (b := 2) hpy
      have hy' := Nat.pow_log_le_self 2 (by omega : y ≠ 0)
      have h6 : 6 ≤ Nat.log 2 y := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have := h4L (Nat.log 2 y) (by omega); unfold M; omega
    have h2 : S.card ≤ y := by simpa using card_le_card (fun p hp => by have := (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1; have := (mem_filter.1 hp).2; rw [mem_Icc]; omega : S ⊆ Icc 1 y)
    exact h1.trans (Nat.pow_le_pow_right (by omega) h2)
  have hx4 : x ≤ 4 ^ (∏ p ∈ S, M p) := by
    have : 4 ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    have hj4 : 4 ≤ 2 ^ j := by
      have : 2 ≤ j := by
        by_contra h
        have : j = 1 := by omega
        have hx6 : x = 6 := by dsimp [x]; rw [this]; norm_num
        have : 16 * 2 ^ 20 ≤ y := by omega
        omega
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) this
    have : 3 * 2 ^ j ≤ 4 ^ j := by nlinarith
    exact this.trans (Nat.pow_le_pow_right (by norm_num) hjN)
  have hlog4 : log (log (log (log (x : ℝ)))) ≤ log 2 + log (log y) := by
    have hxR : (2 : ℝ) ^ 20 ≤ x := by exact_mod_cast (by omega : 2 ^ 20 ≤ x)
    have hx0 : (0 : ℝ) < x := by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) 20]
    have hlx : 13 ≤ log (x : ℝ) := by have := log_le_log (by positivity) hxR; rw [log_pow] at this; push_cast at this; linarith [log_two_gt_d9]
    have hllx : 1 < log (log (x : ℝ)) := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) (by linarith [exp_one_lt_d9])
    have hlllx : 0 < log (log (log (x : ℝ))) := log_pos hllx
    have hyR : (2 : ℝ) ≤ y := by exact_mod_cast (by omega : 2 ≤ y)
    have hNpos : 1 ≤ ∏ p ∈ S, M p := by_contra fun h => by
      have : ∏ p ∈ S, M p = 0 := by omega
      rw [this] at hx4; omega
    have hNR1 : (1 : ℝ) ≤ (∏ p ∈ S, M p : ℕ) := by exact_mod_cast hNpos
    have hl4' : log 4 < 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num; linarith [log_two_lt_d9]
    have h1 : log (x : ℝ) ≤ 2 * (∏ p ∈ S, M p : ℕ) := by
      have := log_le_log hx0 (by exact_mod_cast hx4 : (x : ℝ) ≤ (4 : ℝ) ^ (∏ p ∈ S, M p)); rw [log_pow] at this; nlinarith
    have hlogy : 0 < log (y : ℝ) := log_pos (by linarith)
    have h2 : log (log (x : ℝ)) ≤ (y : ℝ) ^ 2 := by
      have a := log_le_log (by linarith) h1; rw [log_mul (by norm_num) (by positivity)] at a
      have b := log_le_log (by positivity) (by exact_mod_cast hN : ((∏ p ∈ S, M p : ℕ) : ℝ) ≤ (y : ℝ) ^ y); rw [log_pow] at b
      have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by linarith : (0 : ℝ) < y)) (by linarith : (0 : ℝ) ≤ y)
      nlinarith [log_two_lt_d9]
    have h3 : log (log (log (x : ℝ))) ≤ 2 * log y := by have := log_le_log (by linarith) h2; rw [log_pow] at this; push_cast at this; linarith
    have := log_le_log hlllx h3; rwa [log_mul (by norm_num) hlogy.ne'] at this
  have hzR : (2 : ℝ) ^ 20 ≤ z := by exact_mod_cast hz20
  have hz1 : (1 : ℝ) < z := by linarith [one_le_pow₀ (M₀ := ℝ) (n := 20) (by norm_num : (1 : ℝ) ≤ 2)]
  have hlz : 0 < log (z : ℝ) := log_pos hz1
  have hyy : log (log (y : ℝ)) ≤ log 2 + log (log z) := by
    have hyR : (y : ℝ) = 16 * z := by dsimp [y]; push_cast; ring
    have a : log (y : ℝ) ≤ 2 * log z := by rw [hyR, log_mul (by norm_num) (by positivity)]; linarith [log_le_log (by norm_num : (0 : ℝ) < 16) (by linarith : (16 : ℝ) ≤ z)]
    have b := log_le_log (by rw [hyR]; exact log_pos (by linarith)) a; rwa [log_mul (by norm_num) hlz.ne'] at b
  have hLz : 2 * C1 + 2 ≤ log (log (z : ℝ)) := by
    have hzz : exp (exp (2 * C1 + 2)) ≤ z := (Nat.le_ceil _).trans (by exact_mod_cast hz0)
    have a : exp (2 * C1 + 2) ≤ log z := by rw [← log_exp (exp (2 * C1 + 2))]; exact log_le_log (exp_pos _) hzz
    rw [← log_exp (2 * C1 + 2)]; exact log_le_log (exp_pos _) a
  set L := log (log (z : ℝ))
  have hfin : log (log (log (log (x : ℝ)))) ≤ L + 2 := by linarith [log_two_lt_d9]
  have hsum : (L - C1) / 8 ≤ ∑ p ∈ S', (1 : ℝ) / p := by linarith [hmert z hz4]
  have h1 := mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
  have h3 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (x : ℝ) / 16)
  nlinarith

end OMA.E878

theorem OMA.solution : type_of% @Erdos878.erdos_878.variants.H_lower_quadruple_log_infinitely_often := OMA.E878.main
