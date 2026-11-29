import OMAStatements.S_mo_437715

/-!
# Proof of the spectral variation upper bound `2n(n-2)` (MO 437715)

We prove that for any two nonincreasing zero-sum vectors `u, v : Fin n → ℝ` (`n ≥ 2`),
`√(∑ u_i²) * √(∑ v_i²) ≤ (n - 1) * ∑ u_i v_i`, by decomposing `u` and `v` in the
positive cone of the extreme rays `e_k = (n - k - 1, ..., n - k - 1, -(k + 1), ..., -(k + 1))`.
Combined with `∑ λ_i² = tr(A²) ≤ n(n - 1)` and `∑ μ_i² = tr(B²) ≤ n(n - 1)`, this gives
`∑ (λ_i - μ_i)² ≤ 2 n (n - 2)` for all `n ≥ 3`.
-/

namespace OMA.P_mo_437715

open Matrix BigOperators

private def ray (n : ℕ) (k : Fin (n - 1)) (i : Fin n) : ℝ :=
  if i.val ≤ k.val then ((n - 1 - k.val : ℕ) : ℝ) else -((k.val + 1 : ℕ) : ℝ)

private lemma ray_inner_le {n : ℕ} (k l : Fin (n - 1)) (hkl : k.val ≤ l.val) :
    ∑ i : Fin n, ray n k i * ray n l i =
      (n : ℝ) * ((k.val + 1 : ℕ) : ℝ) * ((n - 1 - l.val : ℕ) : ℝ) := by
  have hk : k.val + 1 < n := by omega
  have hl : l.val + 1 < n := by omega
  let S1 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ≤ k.val)
  let S2 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k.val < i.val ∧ i.val ≤ l.val)
  let S3 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => l.val < i.val)
  have hcard1 : S1.card = k.val + 1 := by
    have hbij : S1.card = (Finset.range (k.val + 1)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i _ j _ hij; exact Fin.ext hij
      · intro m hm
        have hm' : m < k.val + 1 := Finset.mem_range.mp hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
  have hcard2 : S2.card = l.val - k.val := by
    have hbij : S2.card = (Finset.Ioc k.val l.val).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ioc.mpr hi
      · intro i _ j _ hij; exact Fin.ext hij
      · intro m hm
        have hm' := Finset.mem_Ioc.mp hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm'
    rw [hbij, Nat.card_Ioc]
  have hcard3 : S3.card = n - 1 - l.val := by
    have hbij : S3.card = (Finset.Ico (l.val + 1) n).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩
      · intro i _ j _ hij; exact Fin.ext hij
      · intro m hm
        have hm' := Finset.mem_Ico.mp hm
        refine ⟨⟨m, hm'.2⟩, ?_, rfl⟩
        simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Nat.card_Ico]
    omega
  have hsplit : (Finset.univ : Finset (Fin n)) = S1 ∪ (S2 ∪ S3) := by
    ext i
    simp only [S1, S2, S3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    omega
  have hdisj1 : Disjoint S1 (S2 ∪ S3) := by
    rw [Finset.disjoint_left]
    intro i hi h23
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h23
    omega
  have hdisj2 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro i hi h3
    simp only [S2, S3, Finset.mem_filter, Finset.mem_univ, true_and] at hi h3
    omega
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hs1 : ∑ i ∈ S1, ray n k i * ray n l i =
      ((k.val + 1 : ℕ) : ℝ) * (((n - 1 - k.val : ℕ) : ℝ) * ((n - 1 - l.val : ℕ) : ℝ)) := by
    have : ∀ i ∈ S1, ray n k i * ray n l i =
        ((n - 1 - k.val : ℕ) : ℝ) * ((n - 1 - l.val : ℕ) : ℝ) := by
      intro i hi
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [ray, hi, le_trans hi hkl]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard1, nsmul_eq_mul]
  have hs2 : ∑ i ∈ S2, ray n k i * ray n l i =
      ((l.val - k.val : ℕ) : ℝ) * (-((k.val + 1 : ℕ) : ℝ) * ((n - 1 - l.val : ℕ) : ℝ)) := by
    have : ∀ i ∈ S2, ray n k i * ray n l i =
        -((k.val + 1 : ℕ) : ℝ) * ((n - 1 - l.val : ℕ) : ℝ) := by
      intro i hi
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h1 : ¬ i.val ≤ k.val := by omega
      simp [ray, h1, hi.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard2, nsmul_eq_mul]
  have hs3 : ∑ i ∈ S3, ray n k i * ray n l i =
      ((n - 1 - l.val : ℕ) : ℝ) * (-((k.val + 1 : ℕ) : ℝ) * -((l.val + 1 : ℕ) : ℝ)) := by
    have : ∀ i ∈ S3, ray n k i * ray n l i =
        -((k.val + 1 : ℕ) : ℝ) * -((l.val + 1 : ℕ) : ℝ) := by
      intro i hi
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h1 : ¬ i.val ≤ k.val := by omega
      have h2 : ¬ i.val ≤ l.val := by omega
      simp [ray, h1, h2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard3, nsmul_eq_mul]
  rw [hs1, hs2, hs3]
  have hcast1 : ((n - 1 - k.val : ℕ) : ℝ) = (n : ℝ) - 1 - (k.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hcast2 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hcast3 : ((l.val - k.val : ℕ) : ℝ) = (l.val : ℝ) - (k.val : ℝ) := by
    rw [Nat.cast_sub hkl]
  rw [hcast1, hcast2, hcast3]
  push_cast
  ring

private lemma ray_norm_sq {n : ℕ} (k : Fin (n - 1)) :
    ∑ i : Fin n, ray n k i ^ 2 =
      (n : ℝ) * ((k.val + 1 : ℕ) : ℝ) * ((n - 1 - k.val : ℕ) : ℝ) := by
  have h := ray_inner_le k k le_rfl
  simpa [sq] using h

private lemma ray_inner_le_mul_norm {n : ℕ} (k l : Fin (n - 1)) :
    ∑ i : Fin n, ray n k i * ray n l i ≤
      Real.sqrt (∑ i : Fin n, ray n k i ^ 2) * Real.sqrt (∑ i : Fin n, ray n l i ^ 2) := by
  suffices h : ∀ a b : Fin (n - 1), a.val ≤ b.val →
      ∑ i : Fin n, ray n a i * ray n b i ≤
        Real.sqrt (∑ i : Fin n, ray n a i ^ 2) * Real.sqrt (∑ i : Fin n, ray n b i ^ 2) by
    rcases le_total k.val l.val with hkl | hlk
    · exact h k l hkl
    · rw [mul_comm]
      have hcomm : (∑ i : Fin n, ray n k i * ray n l i) = ∑ i : Fin n, ray n l i * ray n k i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
      exact h l k hlk
  intro a b hab
  rw [ray_inner_le a b hab, ray_norm_sq a, ray_norm_sq b]
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have ha : a.val + 1 < n := by omega
  have hb : b.val + 1 < n := by omega
  have hna : ((n - 1 - a.val : ℕ) : ℝ) = (n : ℝ) - 1 - (a.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hnb : ((n - 1 - b.val : ℕ) : ℝ) = (n : ℝ) - 1 - (b.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [hna, hnb]
  have habR : (a.val : ℝ) ≤ (b.val : ℝ) := Nat.cast_le.mpr hab
  have hnR : (b.val : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hb
  have hprod : ((a.val : ℝ) + 1) * ((n : ℝ) - 1 - (b.val : ℝ)) ≤
      ((b.val : ℝ) + 1) * ((n : ℝ) - 1 - (a.val : ℝ)) := by nlinarith
  have hpos : 0 ≤ (n : ℝ) ^ 2 * ((a.val : ℝ) + 1) * ((n : ℝ) - 1 - (b.val : ℝ)) := by
    have : 0 ≤ (n : ℝ) - 1 - (b.val : ℝ) := by linarith
    positivity
  push_cast
  nlinarith

private lemma ray_mul_norm_le_inner {n : ℕ} (hn : 2 ≤ n) (k l : Fin (n - 1)) :
    Real.sqrt (∑ i : Fin n, ray n k i ^ 2) * Real.sqrt (∑ i : Fin n, ray n l i ^ 2) ≤
      ((n : ℝ) - 1) * ∑ i : Fin n, ray n k i * ray n l i := by
  suffices h : ∀ a b : Fin (n - 1), a.val ≤ b.val →
      Real.sqrt (∑ i : Fin n, ray n a i ^ 2) * Real.sqrt (∑ i : Fin n, ray n b i ^ 2) ≤
        ((n : ℝ) - 1) * ∑ i : Fin n, ray n a i * ray n b i by
    rcases le_total k.val l.val with hkl | hlk
    · exact h k l hkl
    · rw [mul_comm]
      have hcomm : (∑ i : Fin n, ray n k i * ray n l i) = ∑ i : Fin n, ray n l i * ray n k i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
      exact h l k hlk
  intro a b hab
  rw [ray_inner_le a b hab, ray_norm_sq a, ray_norm_sq b]
  rw [← Real.sqrt_mul (by positivity)]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have ha1 : (1 : ℝ) ≤ ((a.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a.val
  have hb_le : ((b.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have : b.val + 1 ≤ n - 1 := by omega
    have hcast : ((b.val + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
    rw [Nat.cast_sub (by omega)] at hcast
    simpa using hcast
  have hnb1 : (1 : ℝ) ≤ ((n - 1 - b.val : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 - b.val := by omega
    exact_mod_cast this
  have hna_le : ((n - 1 - a.val : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    linarith
  have h1 : ((b.val + 1 : ℕ) : ℝ) * ((n - 1 - a.val : ℕ) : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by
    nlinarith
  have h2 : ((n : ℝ) - 1) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 * (((a.val + 1 : ℕ) : ℝ) * ((n - 1 - b.val : ℕ) : ℝ)) := by
    have hab1 : (1 : ℝ) ≤ ((a.val + 1 : ℕ) : ℝ) * ((n - 1 - b.val : ℕ) : ℝ) := by nlinarith
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hpos : 0 ≤ (n : ℝ) ^ 2 * ((a.val + 1 : ℕ) : ℝ) * ((n - 1 - b.val : ℕ) : ℝ) := by positivity
  nlinarith

private lemma cone_decomp {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ) (hsum : ∑ i : Fin n, u i = 0)
    (i : Fin n) :
    u i = ∑ k : Fin (n - 1),
      ((u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) / (n : ℝ)) * ray n k i := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  suffices h : (n : ℝ) * u i = ∑ k : Fin (n - 1),
      (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) * ray n k i by
    calc u i = ((n : ℝ) * u i) / (n : ℝ) := by field_simp
      _ = (∑ k : Fin (n - 1), (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) * ray n k i) / (n : ℝ) := by rw [h]
      _ = _ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
  -- Rewrite ray n k i = (if i.val ≤ k.val then n else 0) - (k.val + 1)
  have hray : ∀ k : Fin (n - 1),
      ray n k i = (if i.val ≤ k.val then (n : ℝ) else 0) - ((k.val + 1 : ℕ) : ℝ) := by
    intro k
    unfold ray
    split_ifs
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    · push_cast; ring
  simp_rw [hray, mul_sub, Finset.sum_sub_distrib]
  let uE : ℕ → ℝ := fun k => if h : k < n then u ⟨k, h⟩ else 0
  have huE : ∀ (k : ℕ) (hk : k < n), uE k = u ⟨k, hk⟩ := fun k hk => dif_pos hk
  -- First sum: ∑_{k ≥ i} (u_k - u_{k+1}) * n = n * (u_i - u_{n-1})
  have hfirst : (∑ k : Fin (n - 1),
      (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) * (if i.val ≤ k.val then (n : ℝ) else 0)) =
      (n : ℝ) * (u i - u ⟨n - 1, by omega⟩) := by
    have hstep : ∀ m : ℕ, m ≤ n - 1 →
        (∑ k ∈ Finset.Ico m (n - 1), (uE k - uE (k + 1))) =
        uE m - uE (n - 1) := by
      intro m hm
      induction h : (n - 1 - m) generalizing m with
      | zero =>
        have hmeq : m = n - 1 := by omega
        subst hmeq
        simp
      | succ d ih =>
        have hmlt : m < n - 1 := by omega
        rw [Finset.sum_eq_sum_Ico_succ_bot hmlt, ih (m + 1) (by omega) (by omega)]
        ring
    have hconv : (∑ k : Fin (n - 1),
        (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) * (if i.val ≤ k.val then (n : ℝ) else 0)) =
        (n : ℝ) * ∑ k ∈ Finset.Ico i.val (n - 1), (uE k - uE (k + 1)) := by
      rw [Finset.mul_sum]
      have hfilt : (∑ k : Fin (n - 1),
          (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) * (if i.val ≤ k.val then (n : ℝ) else 0)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i.val ≤ k.val),
            (n : ℝ) * (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hfilt]
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hm' := Finset.mem_Ico.mp hm
        refine ⟨⟨m, hm'.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm'.1
      · intro k _
        rw [huE k.val (by omega), huE (k.val + 1) (by omega)]
    rw [hconv, hstep i.val (by omega), huE i.val i.isLt, huE (n - 1) (by omega)]
  -- Second sum: ∑_{k=0}^{n-2} (u_k - u_{k+1}) * (k + 1) = (∑_{j=0}^{n-1} u_j) - n * u_{n-1}
  have hsecond : (∑ k : Fin (n - 1),
      (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) * ((k.val + 1 : ℕ) : ℝ)) =
      (∑ j : Fin n, u j) - (n : ℝ) * u ⟨n - 1, by omega⟩ := by
    have haux : ∀ m : ℕ,
        (∑ k ∈ Finset.range m, (uE k - uE (k + 1)) * ((k + 1 : ℕ) : ℝ)) =
        (∑ j ∈ Finset.range (m + 1), uE j) - ((m + 1 : ℕ) : ℝ) * uE m := by
      intro m
      induction m with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := d + 1)]
        push_cast
        ring
    have hL : (∑ k : Fin (n - 1),
        (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) * ((k.val + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (n - 1), (uE k - uE (k + 1)) * ((k + 1 : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr k.isLt
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm; exact ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩
      · intro k _
        rw [huE k.val (by omega), huE (k.val + 1) (by omega)]
    have hR : (∑ j : Fin n, u j) = ∑ j ∈ Finset.range ((n - 1) + 1), uE j := by
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr (by omega)
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm; exact ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩, Finset.mem_univ _, rfl⟩
      · intro j _; exact (huE j.val j.isLt).symm
    rw [hL, haux (n - 1), ← hR, huE (n - 1) (by omega)]
    have hcast : (((n - 1) + 1 : ℕ) : ℝ) = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      rw [this]
    rw [hcast]
  rw [hfirst, hsecond, hsum]
  ring

private lemma chebyshev_sharp {n : ℕ} (hn : 2 ≤ n) (u v : Fin n → ℝ)
    (hu : Antitone u) (hv : Antitone v)
    (hsu : ∑ i : Fin n, u i = 0) (hsv : ∑ i : Fin n, v i = 0) :
    Real.sqrt (∑ i : Fin n, u i ^ 2) * Real.sqrt (∑ i : Fin n, v i ^ 2) ≤
      ((n : ℝ) - 1) * ∑ i : Fin n, u i * v i := by
  let c : Fin (n - 1) → ℝ := fun k => (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) / (n : ℝ)
  let d : Fin (n - 1) → ℝ := fun k => (v ⟨k.val, by omega⟩ - v ⟨k.val + 1, by omega⟩) / (n : ℝ)
  have hc : ∀ k, 0 ≤ c k := fun k => by
    apply div_nonneg _ (by positivity)
    have hle : (⟨k.val, by omega⟩ : Fin n) ≤ ⟨k.val + 1, by omega⟩ := by
      change k.val ≤ k.val + 1; omega
    linarith [hu hle]
  have hd : ∀ k, 0 ≤ d k := fun k => by
    apply div_nonneg _ (by positivity)
    have hle : (⟨k.val, by omega⟩ : Fin n) ≤ ⟨k.val + 1, by omega⟩ := by
      change k.val ≤ k.val + 1; omega
    linarith [hv hle]
  have hu_eq : ∀ i, u i = ∑ k : Fin (n - 1), c k * ray n k i := cone_decomp hn u hsu
  have hv_eq : ∀ i, v i = ∑ l : Fin (n - 1), d l * ray n l i := cone_decomp hn v hsv
  have hnorm_u : Real.sqrt (∑ i : Fin n, u i ^ 2) ≤
      ∑ k : Fin (n - 1), c k * Real.sqrt (∑ i : Fin n, ray n k i ^ 2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (Real.sqrt_nonneg _), ?_⟩
    have hsq : ∑ i : Fin n, u i ^ 2 =
        ∑ k : Fin (n - 1), ∑ l : Fin (n - 1), c k * c l * ∑ i : Fin n, ray n k i * ray n l i := by
      calc ∑ i : Fin n, u i ^ 2
          = ∑ i : Fin n, (∑ k, c k * ray n k i) * (∑ l, c l * ray n l i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [sq, hu_eq i]
        _ = ∑ i : Fin n, ∑ k, ∑ l, c k * c l * (ray n k i * ray n l i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ k, ∑ i : Fin n, ∑ l, c k * c l * (ray n k i * ray n l i) := Finset.sum_comm
        _ = ∑ k, ∑ l, ∑ i : Fin n, c k * c l * (ray n k i * ray n l i) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.mul_sum]
    rw [hsq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 := ray_inner_le_mul_norm k l
    have h2 : 0 ≤ c k * c l := mul_nonneg (hc k) (hc l)
    calc c k * c l * ∑ i : Fin n, ray n k i * ray n l i
        ≤ c k * c l * (Real.sqrt (∑ i : Fin n, ray n k i ^ 2) *
            Real.sqrt (∑ i : Fin n, ray n l i ^ 2)) := mul_le_mul_of_nonneg_left h1 h2
      _ = (c k * Real.sqrt (∑ i : Fin n, ray n k i ^ 2)) *
            (c l * Real.sqrt (∑ i : Fin n, ray n l i ^ 2)) := by ring
  have hnorm_v : Real.sqrt (∑ i : Fin n, v i ^ 2) ≤
      ∑ l : Fin (n - 1), d l * Real.sqrt (∑ i : Fin n, ray n l i ^ 2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (hd l) (Real.sqrt_nonneg _), ?_⟩
    have hsq : ∑ i : Fin n, v i ^ 2 =
        ∑ k : Fin (n - 1), ∑ l : Fin (n - 1), d k * d l * ∑ i : Fin n, ray n k i * ray n l i := by
      calc ∑ i : Fin n, v i ^ 2
          = ∑ i : Fin n, (∑ k, d k * ray n k i) * (∑ l, d l * ray n l i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [sq, hv_eq i]
        _ = ∑ i : Fin n, ∑ k, ∑ l, d k * d l * (ray n k i * ray n l i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ k, ∑ i : Fin n, ∑ l, d k * d l * (ray n k i * ray n l i) := Finset.sum_comm
        _ = ∑ k, ∑ l, ∑ i : Fin n, d k * d l * (ray n k i * ray n l i) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.mul_sum]
    rw [hsq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 := ray_inner_le_mul_norm k l
    have h2 : 0 ≤ d k * d l := mul_nonneg (hd k) (hd l)
    calc d k * d l * ∑ i : Fin n, ray n k i * ray n l i
        ≤ d k * d l * (Real.sqrt (∑ i : Fin n, ray n k i ^ 2) *
            Real.sqrt (∑ i : Fin n, ray n l i ^ 2)) := mul_le_mul_of_nonneg_left h1 h2
      _ = (d k * Real.sqrt (∑ i : Fin n, ray n k i ^ 2)) *
            (d l * Real.sqrt (∑ i : Fin n, ray n l i ^ 2)) := by ring
  have hinner : ∑ i : Fin n, u i * v i =
      ∑ k : Fin (n - 1), ∑ l : Fin (n - 1), c k * d l * ∑ i : Fin n, ray n k i * ray n l i := by
    calc ∑ i : Fin n, u i * v i
        = ∑ i : Fin n, (∑ k, c k * ray n k i) * (∑ l, d l * ray n l i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hu_eq i, hv_eq i]
      _ = ∑ i : Fin n, ∑ k, ∑ l, c k * d l * (ray n k i * ray n l i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k, ∑ i : Fin n, ∑ l, c k * d l * (ray n k i * ray n l i) := Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i : Fin n, c k * d l * (ray n k i * ray n l i) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum]
  calc Real.sqrt (∑ i : Fin n, u i ^ 2) * Real.sqrt (∑ i : Fin n, v i ^ 2)
      ≤ (∑ k : Fin (n - 1), c k * Real.sqrt (∑ i : Fin n, ray n k i ^ 2)) *
          (∑ l : Fin (n - 1), d l * Real.sqrt (∑ i : Fin n, ray n l i ^ 2)) :=
        mul_le_mul hnorm_u hnorm_v (Real.sqrt_nonneg _)
          (Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (Real.sqrt_nonneg _))
    _ = ∑ k : Fin (n - 1), ∑ l : Fin (n - 1),
          c k * d l * (Real.sqrt (∑ i : Fin n, ray n k i ^ 2) *
            Real.sqrt (∑ i : Fin n, ray n l i ^ 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ ≤ ∑ k : Fin (n - 1), ∑ l : Fin (n - 1),
          c k * d l * (((n : ℝ) - 1) * ∑ i : Fin n, ray n k i * ray n l i) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        exact mul_le_mul_of_nonneg_left (ray_mul_norm_le_inner hn k l) (mul_nonneg (hc k) (hd l))
    _ = ((n : ℝ) - 1) * ∑ i : Fin n, u i * v i := by
        rw [hinner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring

private lemma sum_eigenvalues₀_eq_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i = A.trace := by
  have htr := hA.trace_eq_sum_eigenvalues
  rw [htr]
  symm
  unfold Matrix.IsHermitian.eigenvalues
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm hA.eigenvalues₀

private lemma sum_sq_eigenvalues₀_eq_trace_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i ^ 2 = (A * A).trace := by
  have hspec := hA.spectral_theorem
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hA.eigenvalues
  have hAeq : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hspec
  have hstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAA : A * A = U * (D * D) * star U := by
    calc A * A = (U * D * star U) * (U * D * star U) := by rw [hAeq]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr : (A * A).trace = (D * D).trace := by
    rw [hAA, Matrix.trace_mul_cycle, hstarU, Matrix.one_mul]
  rw [htr]
  have hD : (D * D).trace = ∑ i : Fin n, hA.eigenvalues i ^ 2 := by
    simp [D, Matrix.trace, Matrix.diag, sq]
  rw [hD]
  symm
  unfold Matrix.IsHermitian.eigenvalues
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (fun j => hA.eigenvalues₀ j ^ 2)

private lemma trace_mul_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0)
    (hent : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) :
    (A * A).trace ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  have hsym : ∀ i j, A j i = A i j := fun i j => by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.conjTranspose_apply] using this
  have htr : (A * A).trace = ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym i j, sq]
  rw [htr]
  have hrow : ∀ i : Fin n, ∑ j : Fin n, A i j ^ 2 ≤ (n : ℝ) - 1 := by
    intro i
    have hsplit : ∑ j : Fin n, A i j ^ 2 =
        A i i ^ 2 + ∑ j ∈ Finset.univ.erase i, A i j ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun j => A i j ^ 2) (Finset.mem_univ i)).symm
    rw [hsplit, hdiag i, zero_pow two_ne_zero, zero_add]
    have hle1 : ∑ j ∈ Finset.univ.erase i, A i j ^ 2 ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases hent i j with h | h | h <;> simp [h]
    calc ∑ j ∈ Finset.univ.erase i, A i j ^ 2
        ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := hle1
      _ = ((Finset.univ.erase i).card : ℝ) := by simp
      _ = (n : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          have hpos : 1 ≤ n := Fin.pos i
          rw [Nat.cast_sub hpos]
          simp
  calc ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2
      ≤ ∑ _i : Fin n, ((n : ℝ) - 1) := Finset.sum_le_sum fun i _ => hrow i
    _ = (n : ℝ) * ((n : ℝ) - 1) := by simp; ring

theorem proof_main : ∀ (n : ℕ), 3 ≤ n →
    ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∀ i, A i i = 0) → (∀ i, B i i = 0) →
      (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) →
      (∀ i j, B i j = 0 ∨ B i j = 1 ∨ B i j = -1) →
      ∑ i : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 ≤
        2 * (n : ℝ) * ((n : ℝ) - 2) := by
  intro n hn A B hA hB hAd hBd hAe hBe
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let u : Fin n → ℝ := fun i => hA.eigenvalues₀ (e i)
  let v : Fin n → ℝ := fun i => hB.eigenvalues₀ (e i)
  have hu_anti : Antitone u := fun i j hij => hA.eigenvalues₀_antitone (by simpa [e] using hij)
  have hv_anti : Antitone v := fun i j hij => hB.eigenvalues₀_antitone (by simpa [e] using hij)
  have hsu : ∑ i : Fin n, u i = 0 := by
    have h1 := Equiv.sum_comp e hA.eigenvalues₀
    change ∑ i : Fin n, hA.eigenvalues₀ (e i) = 0
    rw [h1, sum_eigenvalues₀_eq_trace hA]
    simp only [Matrix.trace, Matrix.diag, hAd, Finset.sum_const_zero]
  have hsv : ∑ i : Fin n, v i = 0 := by
    have h1 := Equiv.sum_comp e hB.eigenvalues₀
    change ∑ i : Fin n, hB.eigenvalues₀ (e i) = 0
    rw [h1, sum_eigenvalues₀_eq_trace hB]
    simp only [Matrix.trace, Matrix.diag, hBd, Finset.sum_const_zero]
  have hsq_u : ∑ i : Fin n, u i ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 := Equiv.sum_comp e (fun j => hA.eigenvalues₀ j ^ 2)
    change ∑ i : Fin n, hA.eigenvalues₀ (e i) ^ 2 ≤ _
    rw [h1, sum_sq_eigenvalues₀_eq_trace_mul hA]
    exact trace_mul_le hA hAd hAe
  have hsq_v : ∑ i : Fin n, v i ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 := Equiv.sum_comp e (fun j => hB.eigenvalues₀ j ^ 2)
    change ∑ i : Fin n, hB.eigenvalues₀ (e i) ^ 2 ≤ _
    rw [h1, sum_sq_eigenvalues₀_eq_trace_mul hB]
    exact trace_mul_le hB hBd hBe
  have hgoal_eq :
      (∑ i : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2) =
        ∑ i : Fin n, (u i - v i) ^ 2 :=
    (Equiv.sum_comp e (fun j => (hA.eigenvalues₀ j - hB.eigenvalues₀ j) ^ 2)).symm
  rw [hgoal_eq]
  have hexp : ∑ i : Fin n, (u i - v i) ^ 2 =
      (∑ i : Fin n, u i ^ 2) + (∑ i : Fin n, v i ^ 2) - 2 * ∑ i : Fin n, u i * v i := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  rw [hexp]
  have hcheb := chebyshev_sharp (by omega) u v hu_anti hv_anti hsu hsv
  let x := Real.sqrt (∑ i : Fin n, u i ^ 2)
  let y := Real.sqrt (∑ i : Fin n, v i ^ 2)
  let R := Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hxsq : x ^ 2 = ∑ i : Fin n, u i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hysq : y ^ 2 = ∑ i : Fin n, v i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hRsq : R ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := Real.sq_sqrt (by nlinarith)
  have hxR : x ≤ R := Real.sqrt_le_sqrt hsq_u
  have hyR : y ≤ R := Real.sqrt_le_sqrt hsq_v
  have hinner_ge : x * y / ((n : ℝ) - 1) ≤ ∑ i : Fin n, u i * v i := by
    rw [div_le_iff₀ (by linarith)]
    linarith [hcheb]
  have hstep1 : x ^ 2 + y ^ 2 - 2 * (x * y / ((n : ℝ) - 1)) ≤
      R ^ 2 + y ^ 2 - 2 * (R * y / ((n : ℝ) - 1)) := by
    have hdiff : (R ^ 2 + y ^ 2 - 2 * (R * y / ((n : ℝ) - 1))) -
        (x ^ 2 + y ^ 2 - 2 * (x * y / ((n : ℝ) - 1))) =
        (R - x) * (R + x - 2 * y / ((n : ℝ) - 1)) := by ring
    have h2 : 2 * y / ((n : ℝ) - 1) ≤ y := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hpos : 0 ≤ (R - x) * (R + x - 2 * y / ((n : ℝ) - 1)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hstep2 : R ^ 2 + y ^ 2 - 2 * (R * y / ((n : ℝ) - 1)) ≤
      2 * R ^ 2 - 2 * (R ^ 2 / ((n : ℝ) - 1)) := by
    have hdiff : (2 * R ^ 2 - 2 * (R ^ 2 / ((n : ℝ) - 1))) -
        (R ^ 2 + y ^ 2 - 2 * (R * y / ((n : ℝ) - 1))) =
        (R - y) * (R + y - 2 * R / ((n : ℝ) - 1)) := by ring
    have h2 : 2 * R / ((n : ℝ) - 1) ≤ R := by
      rw [div_le_iff₀ (by linarith)]
      have hR0 : 0 ≤ R := Real.sqrt_nonneg _
      nlinarith
    have hpos : 0 ≤ (R - y) * (R + y - 2 * R / ((n : ℝ) - 1)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hfinal : 2 * R ^ 2 - 2 * (R ^ 2 / ((n : ℝ) - 1)) = 2 * (n : ℝ) * ((n : ℝ) - 2) := by
    rw [hRsq]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  linarith [hxsq, hysq, hinner_ge, hstep1, hstep2, hfinal]

end OMA.P_mo_437715

theorem OMA.solution : type_of% @OMA.S_mo_437715.main := OMA.P_mo_437715.proof_main
