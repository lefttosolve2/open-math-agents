import OMAStatements.S_mo_393960
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace OMA.Aux

open Finset

lemma geo0 (x : ℂ) (n : ℕ) (hx : x ≠ 1) (hn : x ^ n = 1) :
    ∑ i ∈ range n, x ^ i = 0 := by
  rw [geom_sum_eq hx, hn]; simp

lemma orth (N : ℕ) (hN : 0 < N) (u : ℂ) (hu : IsPrimitiveRoot u (N * N)) (m : ℤ) :
    ∑ a ∈ range N, ∑ b ∈ range N, u ^ (((a : ℤ) + N * b) * m)
      = if ((N * N : ℕ) : ℤ) ∣ m then ((N * N : ℕ) : ℂ) else 0 := by
  have hu0 : u ≠ 0 := hu.ne_zero (by positivity)
  have key : ∀ a b : ℕ, u ^ (((a : ℤ) + N * b) * m) = (u ^ m) ^ a * ((u ^ m) ^ N) ^ b := by
    intro a b
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hu0]
    congr 1; push_cast; ring
  simp_rw [key, ← Finset.mul_sum, ← Finset.sum_mul]
  have hvM : ((u ^ m) ^ N) ^ N = 1 := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu.pow_eq_one, one_zpow]
  split_ifs with hd
  · have : u ^ m = 1 := (hu.zpow_eq_one_iff_dvd m).2 hd
    simp [this]
  · have hv : u ^ m ≠ 1 := fun h => hd ((hu.zpow_eq_one_iff_dvd m).1 h)
    by_cases hvN : (u ^ m) ^ N = 1
    · rw [geo0 _ _ hv hvN, zero_mul]
    · rw [geo0 _ _ hvN hvM, mul_zero]

lemma count_le (M : ℕ) (hM : 0 < M) (k : ℤ) :
    ∑ j ∈ range M, ‖(if (M : ℤ) ∣ (k - j) then (M : ℂ) else 0)‖ ≤ M := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  set j0 := (k % (M : ℤ)).toNat
  rw [Finset.sum_eq_single j0]
  · split_ifs <;> simp
  · intro j hj hne
    rw [if_neg]; · simp
    intro hd
    apply hne
    have h1 : (j : ℤ) % M = k % M := (Int.modEq_iff_dvd.mpr hd)
    have h2 : (j : ℤ) % M = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.mp hj)
    have : (j : ℤ) = k % M := h2 ▸ h1
    omega
  · intro h; exfalso; apply h
    rw [Finset.mem_range]
    have := Int.emod_lt_of_pos k hM'
    have := Int.emod_nonneg k hM'.ne'
    omega

lemma dvd_iff_mod (N : ℕ) (hN : 0 < N) (a j : ℕ) (ha : a < N) :
    (N : ℤ) ∣ ((a : ℤ) - j) ↔ a = j % N := by
  constructor
  · intro hd
    have h1 : (j : ℤ) % N = (a : ℤ) % N := Int.modEq_iff_dvd.mpr hd
    have h2 : (a : ℤ) % N = a := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha)
    have h3 : ((j % N : ℕ) : ℤ) = (j : ℤ) % N := by push_cast; rfl
    omega
  · intro h
    subst h
    refine ⟨-((j / N : ℕ) : ℤ), ?_⟩
    have := Nat.mod_add_div j N
    have h4 : ((j % N : ℕ) : ℤ) + N * ((j / N : ℕ) : ℤ) = j := by exact_mod_cast this
    linarith

lemma chirp (N : ℕ) (hN : 0 < N) (u : ℂ) (hu : IsPrimitiveRoot u (N * N)) (j : ℕ) :
    ‖∑ a ∈ range N, ∑ b ∈ range N, u ^ ((N : ℤ) * a * b) * u ^ (-(((a : ℤ) + N * b) * j))‖ = N := by
  have hu0 : u ≠ 0 := hu.ne_zero (by positivity)
  have hu1 : ‖u‖ = 1 := hu.norm'_eq_one (by positivity)
  have key : ∀ a b : ℕ, u ^ ((N : ℤ) * a * b) * u ^ (-(((a : ℤ) + N * b) * j))
      = u ^ (-((a : ℤ) * j)) * (u ^ ((N : ℤ) * ((a : ℤ) - j))) ^ b := by
    intro a b
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hu0]
    congr 1; push_cast; ring
  simp_rw [key, ← Finset.mul_sum]
  have inner : ∀ a ∈ range N, ∑ b ∈ range N, (u ^ ((N : ℤ) * ((a : ℤ) - j))) ^ b
      = if a = j % N then (N : ℂ) else 0 := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have hw : (u ^ ((N : ℤ) * ((a : ℤ) - j))) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      apply (hu.zpow_eq_one_iff_dvd _).2
      refine ⟨(a : ℤ) - j, ?_⟩; push_cast; ring
    have iff1 : u ^ ((N : ℤ) * ((a : ℤ) - j)) = 1 ↔ a = j % N := by
      rw [hu.zpow_eq_one_iff_dvd, ← dvd_iff_mod N hN a j ha']
      push_cast
      exact mul_dvd_mul_iff_left (by exact_mod_cast hN.ne')
    split_ifs with h
    · rw [iff1.2 h]; simp
    · exact geo0 _ _ (fun h' => h (iff1.1 h')) hw
  rw [Finset.sum_congr rfl (fun a ha => by rw [inner a ha])]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (range N) (j % N)]
  rw [if_pos (Finset.mem_range.mpr (Nat.mod_lt _ hN))]
  rw [norm_mul, norm_zpow, hu1, one_zpow, one_mul]
  simp

lemma core (N : ℕ) (hN : 0 < N) (u : ℂ) (hu : IsPrimitiveRoot u (N * N)) (s : Finset ℤ)
    (g : ℤ → ℂ) (θ : ℝ)
    (h : ∀ a < N, ∀ b < N,
      ‖(∑ k ∈ s, g k * u ^ (((a : ℤ) + N * b) * k)) - u ^ ((N : ℤ) * a * b)‖ ≤ θ) :
    (N : ℝ) ≤ ∑ k ∈ s, ‖g k‖ + ((N * N : ℕ) : ℝ) * θ := by
  have hu0 : u ≠ 0 := hu.ne_zero (by positivity)
  have hu1 : ‖u‖ = 1 := hu.norm'_eq_one (by positivity)
  have hM : 0 < N * N := by positivity
  set M := N * N with hMdef
  have hθ : 0 ≤ θ := le_trans (norm_nonneg _) (h 0 hN 0 hN)
  set T : ℕ → ℂ := fun j => ∑ a ∈ range N, ∑ b ∈ range N,
    (∑ k ∈ s, g k * u ^ (((a : ℤ) + N * b) * k)) * u ^ (-(((a : ℤ) + N * b) * j)) with hTdef
  set C : ℕ → ℂ := fun j => ∑ a ∈ range N, ∑ b ∈ range N,
    u ^ ((N : ℤ) * a * b) * u ^ (-(((a : ℤ) + N * b) * j)) with hCdef
  have hT : ∀ j : ℕ, T j = ∑ k ∈ s, g k *
      (if ((M : ℕ) : ℤ) ∣ (k - j) then ((M : ℕ) : ℂ) else 0) := by
    intro j
    have horth : ∀ m : ℤ, (∑ a ∈ range N, ∑ b ∈ range N, u ^ (((a : ℤ) + N * b) * m))
        = if ((M : ℕ) : ℤ) ∣ m then ((M : ℕ) : ℂ) else 0 := orth N hN u hu
    simp_rw [← horth, Finset.mul_sum]
    rw [hTdef]
    dsimp only
    calc _ = ∑ a ∈ range N, ∑ b ∈ range N, ∑ k ∈ s,
          g k * u ^ (((a : ℤ) + N * b) * (k - j)) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [mul_assoc, ← zpow_add₀ hu0]
          congr 2; ring
      _ = ∑ a ∈ range N, ∑ k ∈ s, ∑ b ∈ range N,
          g k * u ^ (((a : ℤ) + N * b) * (k - j)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hTsum : ∑ j ∈ range M, ‖T j‖ ≤ (M : ℝ) * ∑ k ∈ s, ‖g k‖ := by
    calc ∑ j ∈ range M, ‖T j‖
        ≤ ∑ j ∈ range M, ∑ k ∈ s, ‖g k‖ *
            ‖(if ((M : ℕ) : ℤ) ∣ (k - j) then ((M : ℕ) : ℂ) else 0)‖ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hT j]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp only [norm_mul]
      _ = ∑ k ∈ s, ‖g k‖ * ∑ j ∈ range M,
            ‖(if ((M : ℕ) : ℤ) ∣ (k - j) then ((M : ℕ) : ℂ) else 0)‖ := by
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ s, ‖g k‖ * (M : ℝ) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          exact mul_le_mul_of_nonneg_left (count_le M hM k) (norm_nonneg _)
      _ = (M : ℝ) * ∑ k ∈ s, ‖g k‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
  have hdiff : ∀ j : ℕ, ‖T j - C j‖ ≤ (M : ℝ) * θ := by
    intro j
    rw [hTdef, hCdef]
    simp only [← Finset.sum_sub_distrib, ← sub_mul]
    calc _ ≤ ∑ a ∈ range N, ‖∑ b ∈ range N, ((∑ k ∈ s, g k * u ^ (((a : ℤ) + N * b) * k))
              - u ^ ((N : ℤ) * a * b)) * u ^ (-(((a : ℤ) + N * b) * j))‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ range N, ∑ b ∈ range N, θ := by
          refine Finset.sum_le_sum (fun a ha => (norm_sum_le _ _).trans
            (Finset.sum_le_sum (fun b hb => ?_)))
          rw [norm_mul, norm_zpow, hu1, one_zpow, mul_one]
          exact h a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)
      _ = (M : ℝ) * θ := by simp [hMdef]; ring
  have hj : ∀ j : ℕ, (N : ℝ) ≤ ‖T j‖ + (M : ℝ) * θ := by
    intro j
    have h1 := chirp N hN u hu j
    have h2 := norm_sub_norm_le (C j) (T j)
    rw [norm_sub_rev] at h2
    have h3 := hdiff j
    have : ‖C j‖ = N := h1
    linarith
  have hsum : (M : ℝ) * N ≤ (M : ℝ) * ∑ k ∈ s, ‖g k‖ + (M : ℝ) * ((M : ℝ) * θ) := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ range M) => hj j)
    rw [Finset.sum_add_distrib] at this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have : (N : ℝ) ≤ ∑ k ∈ s, ‖g k‖ + (M : ℝ) * θ := by
    rw [← mul_add] at hsum
    exact le_of_mul_le_mul_left hsum hMpos
  exact this

end OMA.Aux


namespace OMA.Aux2
open OMA.S_mo_393960 Finset

lemma far (N : ℕ) (p : ℕ → ℕ → Circle) (L ε : ℝ) (hεL : ε ≤ L / 2)
    (hsep : ∀ a b a' b', a < N → b < N → a' < N → b' < N →
      ¬ (a = a' ∧ b = b') → L ≤ ‖(p a b : ℂ) - p a' b'‖)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ a b, δ a b < ε) (f : ℕ → ℕ → C(Circle, ℂ))
    (hbump : ∀ a b, IsBump (p a b) (δ a b) (f a b)) :
    ∀ a b a' b', a < N → b < N → a' < N → b' < N → ¬ (a = a' ∧ b = b') →
      ∀ z : Circle, ‖(z : ℂ) - p a' b'‖ ≤ δ a' b' → ‖f a b z‖ < ε := by
  intro a b a' b' ha hb ha' hb' hne z hz
  have h1 := hsep a b a' b' ha hb ha' hb' hne
  have h2 : δ a b < ‖(z : ℂ) - p a b‖ := by
    by_contra hcon
    push_neg at hcon
    have : ‖(p a b : ℂ) - p a' b'‖ ≤ ‖(z : ℂ) - p a b‖ + ‖(z : ℂ) - p a' b'‖ := by
      calc ‖(p a b : ℂ) - p a' b'‖ = ‖((z : ℂ) - p a' b') - ((z : ℂ) - p a b)‖ := by ring_nf
        _ ≤ ‖(z : ℂ) - p a' b'‖ + ‖(z : ℂ) - p a b‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have := hδ a b; have := hδ a' b'
    linarith
  exact lt_trans ((hbump a b).2.2.2 z h2) (hδ a b)

lemma sup_bound (N : ℕ) (p : ℕ → ℕ → Circle) (L ε : ℝ) (hεL : ε ≤ L / 2)
    (hsep : ∀ a b a' b', a < N → b < N → a' < N → b' < N →
      ¬ (a = a' ∧ b = b') → L ≤ ‖(p a b : ℂ) - p a' b'‖)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ a b, δ a b < ε) (f : ℕ → ℕ → C(Circle, ℂ))
    (hbump : ∀ a b, IsBump (p a b) (δ a b) (f a b)) (c : ℕ → ℕ → ℂ)
    (hc1 : ∀ a b, ‖c a b‖ = 1) (hε0 : 0 < ε) :
    ‖∑ a ∈ range N, ∑ b ∈ range N, c a b • f a b‖ ≤ (N * N : ℕ) * ε + 1 := by
  have hfar := far N p L ε hεL hsep δ hδ f hbump
  have hGapp : ∀ z, (∑ a ∈ range N, ∑ b ∈ range N, c a b • f a b) z
      = ∑ a ∈ range N, ∑ b ∈ range N, c a b * f a b z := by
    intro z; simp [ContinuousMap.sum_apply]
  have hfnorm : ∀ a b z, ‖f a b z‖ ≤ 1 + ε := by
    intro a b z
    refine (ContinuousMap.norm_coe_le_norm _ z).trans ((hbump a b).2.2.1.trans ?_)
    linarith [hδ a b]
  refine (ContinuousMap.norm_le _ (by positivity)).2 (fun z => ?_)
  obtain ⟨a0, b0, h0⟩ : ∃ a0 b0 : ℕ, ∀ a b, a < N → b < N → ¬ (a = a0 ∧ b = b0) →
      ‖f a b z‖ < ε := by
    by_cases hex : ∃ a0 < N, ∃ b0 < N, ‖(z : ℂ) - p a0 b0‖ ≤ δ a0 b0
    · obtain ⟨a0, ha0, b0, hb0, hz⟩ := hex
      exact ⟨a0, b0, fun a b ha hb hne => hfar a b a0 b0 ha hb ha0 hb0 hne z hz⟩
    · push_neg at hex
      refine ⟨0, 0, fun a b ha hb _ => ?_⟩
      exact lt_trans ((hbump a b).2.2.2 z (hex a ha b hb)) (hδ a b)
  rw [hGapp]
  have hterm : ∀ a ∈ range N, ∀ b ∈ range N,
      ‖c a b * f a b z‖ ≤ ε + (if a = a0 then (if b = b0 then (1 : ℝ) else 0) else 0) := by
    intro a ha b hb
    rw [norm_mul, hc1, one_mul]
    by_cases hab : a = a0 ∧ b = b0
    · rw [if_pos hab.1, if_pos hab.2]; linarith [hfnorm a b z]
    · have := h0 a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
      have : (0 : ℝ) ≤ (if a = a0 then (if b = b0 then (1 : ℝ) else 0) else 0) := by
        split_ifs <;> norm_num
      linarith
  calc ‖∑ a ∈ range N, ∑ b ∈ range N, c a b * f a b z‖
      ≤ ∑ a ∈ range N, ∑ b ∈ range N,
        (ε + (if a = a0 then (if b = b0 then (1 : ℝ) else 0) else 0)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => (norm_sum_le _ _).trans
          (Finset.sum_le_sum (fun b hb => hterm a ha b hb))))
    _ ≤ (N * N : ℕ) * ε + 1 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have e : ∀ a, (∑ b ∈ range N, (if a = a0 then (if b = b0 then (1 : ℝ) else 0) else 0))
            = if a = a0 then (if b0 ∈ range N then 1 else 0) else 0 := by
          intro a; split_ifs <;> simp_all
        simp_rw [e]
        rw [Finset.sum_ite_eq']
        have : (if a0 ∈ range N then (if b0 ∈ range N then (1 : ℝ) else 0) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        push_cast
        nlinarith

lemma val_bound (N : ℕ) (p : ℕ → ℕ → Circle) (L ε : ℝ) (hεL : ε ≤ L / 2)
    (hsep : ∀ a b a' b', a < N → b < N → a' < N → b' < N →
      ¬ (a = a' ∧ b = b') → L ≤ ‖(p a b : ℂ) - p a' b'‖)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ a b, δ a b < ε) (f : ℕ → ℕ → C(Circle, ℂ))
    (hbump : ∀ a b, IsBump (p a b) (δ a b) (f a b)) (c : ℕ → ℕ → ℂ)
    (hc1 : ∀ a b, ‖c a b‖ = 1) (hε0 : 0 < ε) :
    ∀ a' b', a' < N → b' < N →
      ‖(∑ a ∈ range N, ∑ b ∈ range N, c a b • f a b) (p a' b') - c a' b'‖ ≤ (N * N : ℕ) * ε := by
  have hfar := far N p L ε hεL hsep δ hδ f hbump
  have hGapp : ∀ z, (∑ a ∈ range N, ∑ b ∈ range N, c a b • f a b) z
      = ∑ a ∈ range N, ∑ b ∈ range N, c a b * f a b z := by
    intro z; simp [ContinuousMap.sum_apply]
  intro a' b' ha' hb'
  rw [hGapp]
  have hsplit : (∑ a ∈ range N, ∑ b ∈ range N, c a b * f a b (p a' b')) - c a' b'
      = ∑ a ∈ range N, ∑ b ∈ range N, (if a = a' ∧ b = b' then 0 else c a b * f a b (p a' b')) := by
    have : (∑ a ∈ range N, ∑ b ∈ range N, (if a = a' ∧ b = b' then c a b * f a b (p a' b') else 0))
        = c a' b' := by
      rw [Finset.sum_eq_single a', Finset.sum_eq_single b']
      · simp [(hbump a' b').2.1]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.2 hb') h
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_range.2 ha') h
    rw [← this, ← sub_eq_zero]
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    split_ifs <;> ring
  rw [hsplit]
  calc _ ≤ ∑ a ∈ range N, ∑ b ∈ range N, ε :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => (norm_sum_le _ _).trans
          (Finset.sum_le_sum (fun b hb => ?_))))
    _ = (N * N : ℕ) * ε := by simp; ring
  split_ifs with hab
  · simp; exact hε0.le
  · rw [norm_mul, hc1, one_mul]
    exact (hfar a b a' b' (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) ha' hb' hab
      (p a' b') (by simp; exact (hbump a' b').1.le)).le

end OMA.Aux2

open OMA.S_mo_393960 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393960.main) := by
  rintro ⟨E, ⟨C, hC, hS⟩, -, hB⟩
  set N : ℕ := ⌈3 * C + 2⌉₊ with hNdef
  have hNC : 3 * C + 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN : 0 < N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  set M : ℕ := N * N with hMdef
  have hM : 0 < M := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set u : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℕ)) with hudef
  have hu : IsPrimitiveRoot u M := Complex.isPrimitiveRoot_exp M hM.ne'
  have hu1 : ‖u‖ = 1 := hu.norm'_eq_one hM.ne'
  set ζc : Circle := Circle.exp (2 * Real.pi / M) with hζdef
  have hζ : (ζc : ℂ) = u := by
    rw [hζdef, Circle.coe_exp, hudef]; congr 1; push_cast; ring
  set p : ℕ → ℕ → Circle := fun a b => ζc ^ (a + N * b) with hpdef
  have hpc : ∀ a b, (p a b : ℂ) = u ^ (a + N * b) := by
    intro a b; simp [hpdef, Circle.coe_pow, hζ]
  have hfin : ∀ a b, IsOfFinOrder (p a b) := by
    intro a b
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, Circle.coe_injective ?_⟩
    rw [Circle.coe_pow, hpc, Circle.coe_one, ← pow_mul, mul_comm, pow_mul, hu.pow_eq_one, one_pow]
  -- injectivity
  have hinj : ∀ a b a' b', a < N → b < N → a' < N → b' < N → p a b = p a' b' →
      a = a' ∧ b = b' := by
    intro a b a' b' ha hb ha' hb' h
    have h1 : u ^ (a + N * b) = u ^ (a' + N * b') := by rw [← hpc, ← hpc, h]
    have lt1 : a + N * b < M := by
      have : a + N * b < N * (b + 1) := by nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ hb)
    have lt2 : a' + N * b' < M := by
      have : a' + N * b' < N * (b' + 1) := by nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ hb')
    have h2 := hu.pow_inj lt1 lt2 h1
    have e1 : (a + N * b) % N = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have e2 : (a' + N * b') % N = a' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
    have haa : a = a' := by rw [← e1, ← e2, h2]
    subst haa
    refine ⟨rfl, ?_⟩
    have := Nat.eq_of_mul_eq_mul_left hN (Nat.add_left_cancel h2)
    exact this
  -- separation
  obtain ⟨L, hL, hsep⟩ : ∃ L : ℝ, 0 < L ∧ ∀ a b a' b', a < N → b < N → a' < N → b' < N →
      ¬ (a = a' ∧ b = b') → L ≤ ‖(p a b : ℂ) - p a' b'‖ := by
    classical
    set D := ((range N ×ˢ range N) ×ˢ (range N ×ˢ range N)).filter
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => ¬ (x.1.1 = x.2.1 ∧ x.1.2 = x.2.2)) with hD
    by_cases hne : D.Nonempty
    · refine ⟨D.inf' hne (fun x => ‖(p x.1.1 x.1.2 : ℂ) - p x.2.1 x.2.2‖), ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro x hx
        rw [hD, Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
          Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range] at hx
        apply norm_pos_iff.2
        intro h0
        apply hx.2
        exact hinj _ _ _ _ hx.1.1.1 hx.1.1.2 hx.1.2.1 hx.1.2.2
          (Circle.coe_injective (sub_eq_zero.1 h0))
      · intro a b a' b' ha hb ha' hb' hne'
        apply Finset.inf'_le (f := fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
          ‖(p x.1.1 x.1.2 : ℂ) - p x.2.1 x.2.2‖) (b := ((a, b), (a', b')))
        rw [hD, Finset.mem_filter]
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨ha, hb⟩, ha', hb'⟩, hne'⟩
    · refine ⟨1, one_pos, ?_⟩
      intro a b a' b' ha hb ha' hb' hne'
      exfalso; apply hne
      refine ⟨((a, b), (a', b')), ?_⟩
      rw [hD, Finset.mem_filter]
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨ha, hb⟩, ha', hb'⟩, hne'⟩
  set ε : ℝ := min (L / 2) (1 / (2 * M * M)) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have hεL : ε ≤ L / 2 := min_le_left _ _
  have hεM : ε ≤ 1 / (2 * M * M) := min_le_right _ _
  have hMε : (M : ℝ) * ε ≤ 1 / (2 * M) := by
    calc (M : ℝ) * ε ≤ M * (1 / (2 * M * M)) := mul_le_mul_of_nonneg_left hεM hMr.le
      _ = 1 / (2 * M) := by field_simp
  have hMε1 : (M : ℝ) * ε ≤ 1 / 2 := by
    refine hMε.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hε1 : ε ≤ 1 / 2 := by nlinarith
  choose δ hδ f hf hbump using fun a b => hB (p a b) (hfin a b) ε hε0
  set c : ℕ → ℕ → ℂ := fun a b => u ^ ((N : ℤ) * a * b) with hcdef
  have hc1 : ∀ a b, ‖c a b‖ = 1 := by intro a b; simp [hcdef, norm_zpow, hu1]
  set G : C(Circle, ℂ) := ∑ a ∈ range N, ∑ b ∈ range N, c a b • f a b with hGdef
  have hGmem : G ∈ spectralSpan E :=
    Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (hf a b)))
  have hGapp : ∀ z, G z = ∑ a ∈ range N, ∑ b ∈ range N, c a b * f a b z := by
    intro z; simp [hGdef, ContinuousMap.sum_apply]
  have hGnorm : ‖G‖ ≤ (M : ℝ) * ε + 1 :=
    OMA.Aux2.sup_bound N p L ε hεL hsep δ hδ f hbump c hc1 hε0
  have hGval := OMA.Aux2.val_bound N p L ε hεL hsep δ hδ f hbump c hc1 hε0
  set η : ℝ := 1 / (2 * M) with hηdef
  have hη : 0 < η := by positivity
  have hMη : (M : ℝ) * η = 1 / 2 := by rw [hηdef]; field_simp
  have hη1 : η ≤ 1 / 2 := by
    rw [hηdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hGcl : G ∈ closure ((Submodule.span ℂ (character '' E) : Submodule ℂ C(Circle, ℂ)) :
      Set C(Circle, ℂ)) := by
    have := hGmem
    unfold spectralSpan at this
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at this
    exact this
  obtain ⟨Q, hQ, hdist⟩ := Metric.mem_closure_iff.1 hGcl η hη
  obtain ⟨l, hl, hlQ⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hQ
  have hsub : (l.support : Set ℤ) ⊆ E := (Finsupp.mem_supported ℂ l).1 hl
  have hQsum : Q = ∑ k ∈ l.support, l k • character k := by
    rw [← hlQ, Finsupp.linearCombination_apply, Finsupp.sum]
  have hSid := hS l.support hsub l
  rw [← hQsum] at hSid
  rw [dist_eq_norm] at hdist
  have hQnorm : ‖Q‖ ≤ 2 := by
    have := norm_sub_norm_le Q G
    rw [norm_sub_rev] at this
    linarith
  have hchar : ∀ a b : ℕ, ∀ k : ℤ, character k (p a b) = u ^ (((a : ℤ) + N * b) * k) := by
    intro a b k
    show ((p a b ^ k : Circle) : ℂ) = _
    rw [Circle.coe_zpow, hpc, ← zpow_natCast, ← zpow_mul]
    push_cast; rfl
  have hcore := OMA.Aux.core N hN u hu l.support l ((M : ℝ) * ε + η) (by
    intro a ha b hb
    have hQapp : Q (p a b) = ∑ k ∈ l.support, l k * u ^ (((a : ℤ) + N * b) * k) := by
      rw [hQsum, ContinuousMap.sum_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [ContinuousMap.smul_apply, hchar, smul_eq_mul]
    rw [← hQapp]
    have h1 : ‖Q (p a b) - G (p a b)‖ ≤ ‖Q - G‖ := by
      rw [← ContinuousMap.sub_apply]; exact ContinuousMap.norm_coe_le_norm _ _
    have h2 := hGval a b ha hb
    have h3 : Q (p a b) - c a b = (Q (p a b) - G (p a b)) + (G (p a b) - c a b) := by ring
    have h4 : u ^ ((N : ℤ) * a * b) = c a b := rfl
    rw [h4, h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev] at hdist
    have : ‖Q - G‖ = ‖G - Q‖ := norm_sub_rev _ _
    linarith)
  have hMMε : (M : ℝ) * ((M : ℝ) * ε) ≤ 1 / 2 := by
    calc (M : ℝ) * ((M : ℝ) * ε) ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hMε hMr.le
      _ = 1 / 2 := by field_simp
  have hCQ : C * ‖Q‖ ≤ C * 2 := mul_le_mul_of_nonneg_left hQnorm hC.le
  have : ((N * N : ℕ) : ℝ) * ((M : ℝ) * ε + η) ≤ 1 := by
    have e : ((N * N : ℕ) : ℝ) = (M : ℝ) := rfl
    rw [e, mul_add]; linarith
  linarith
