import OMAStatements.S_mo_510424
import Mathlib

namespace Mo510424

def g (m : ℕ) : ℕ := if m % 2 = 0 then m + 1 else m - 1

lemma g_g (m : ℕ) : g (g m) = m := by
  unfold g
  split_ifs <;> omega

lemma g_lt (n m : ℕ) (h : m < 2*n+3+1) : g m < 2*n+3+1 := by
  unfold g
  split_ifs <;> omega

def phiFun (n : ℕ) (k : Fin (2*n+3+1)) : Fin (2*n+3+1) := ⟨g k.val, g_lt n k.val k.isLt⟩

lemma phiFun_inv (n : ℕ) : Function.Involutive (phiFun n) := by
  intro k
  apply Fin.ext
  simp [phiFun, g_g]

def phi (n : ℕ) : Equiv.Perm (Fin (2*n+3+1)) := Function.Involutive.toPerm (phiFun n) (phiFun_inv n)

lemma phi_val (n : ℕ) (k : Fin (2*n+3+1)) : ((phi n) k).val = g k.val := rfl

def K (n : ℕ) : Finset (Fin (2*n+3+1)) :=
  Finset.univ.filter (fun k : Fin (2*n+3+1) => k.val % 2 = 0 ∧ 2 ≤ k.val ∧ k.val ≤ 2*n)

lemma mem_K (n : ℕ) (k : Fin (2*n+3+1)) : k ∈ K n ↔ (k.val % 2 = 0 ∧ 2 ≤ k.val ∧ k.val ≤ 2*n) := by
  simp [K]

lemma phi_val_K (n : ℕ) (k : Fin (2*n+3+1)) (hk : k ∈ K n) : ((phi n) k).val = k.val + 1 := by
  rw [phi_val]
  have := (mem_K n k).1 hk
  unfold g
  split_ifs <;> omega

lemma choose_ge (n : ℕ) : ∀ k, 1 ≤ k → k + 1 ≤ n → n ≤ n.choose k := by
  induction n with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    intro k h1 h2
    obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_zero_or_pos k' with h | h
    · subst h
      simp
    · have := ih k' h (by omega)
      have h3 : 1 ≤ n.choose (k'+1) := Nat.choose_pos (by omega)
      omega

lemma choose_gt (N k : ℕ) (hN : 5 ≤ N) (h1 : 2 ≤ k) (h2 : k + 2 ≤ N) : N + 1 < N.choose k := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  rw [Nat.choose_succ_succ']
  have a := choose_ge n k' (by omega) (by omega)
  have b := choose_ge n (k'+1) (by omega) (by omega)
  omega

lemma sum_all (N : ℕ) : ∑ m ∈ Finset.range (N+1), (N.choose m : ℝ) = 2^N := by
  exact_mod_cast Nat.sum_range_choose N

lemma sum_alt (N : ℕ) (hN : N ≠ 0) :
    ∑ m ∈ Finset.range (N+1), ((-1:ℝ)^m * (N.choose m : ℝ)) = 0 := by
  have := Int.alternating_sum_range_choose_of_ne hN
  have h2 := congrArg (Int.cast : ℤ → ℝ) this
  push_cast at h2
  exact h2

lemma sum_even (N : ℕ) (hN : N ≠ 0) :
    ∑ m ∈ Finset.range (N+1), (if m % 2 = 0 then (N.choose m : ℝ) else 0) = 2^N/2 := by
  have e : ∀ m ∈ Finset.range (N+1), (if m % 2 = 0 then (N.choose m : ℝ) else 0)
      = ((N.choose m : ℝ) + (-1:ℝ)^m * (N.choose m : ℝ))/2 := by
    intro m _
    rcases Nat.even_or_odd m with h | h
    · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]; ring
    · rw [if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]; ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_add_distrib, sum_all, sum_alt N hN]
  ring

lemma sum_odd (N : ℕ) (hN : N ≠ 0) :
    ∑ m ∈ Finset.range (N+1), (if m % 2 = 1 then (N.choose m : ℝ) else 0) = 2^N/2 := by
  have e : ∀ m ∈ Finset.range (N+1), (if m % 2 = 1 then (N.choose m : ℝ) else 0)
      = ((N.choose m : ℝ) - (-1:ℝ)^m * (N.choose m : ℝ))/2 := by
    intro m _
    rcases Nat.even_or_odd m with h | h
    · rw [if_neg (by have := Nat.even_iff.mp h; omega), h.neg_one_pow]; ring
    · rw [if_pos (Nat.odd_iff.mp h), h.neg_one_pow]; ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_sub_distrib, sum_all, sum_alt N hN]
  ring

lemma sum_odd_shift (N : ℕ) (hN : N ≠ 0) :
    ∑ m ∈ Finset.range (N+1), (if (m+1) % 2 = 1 then (N.choose (m+1) : ℝ) else 0) = 2^N/2 := by
  have h1 := Finset.sum_range_succ (fun m => if m % 2 = 1 then (N.choose m : ℝ) else 0) (N+1)
  have h2 := Finset.sum_range_succ' (fun m => if m % 2 = 1 then (N.choose m : ℝ) else 0) (N+1)
  rw [h2, sum_odd N hN] at h1
  simp only [Nat.choose_succ_self, Nat.cast_zero, ite_self, add_zero] at h1
  simpa using h1

lemma sum_filter_fin (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (a : ℕ → ℝ) :
    ∑ k ∈ (Finset.univ.filter (fun k : Fin n => p k.val)), a k.val
      = ∑ m ∈ Finset.range n, if p m then a m else 0 := by
  rw [Finset.sum_filter]
  exact Fin.sum_univ_eq_sum_range (fun m => if p m then a m else 0) n

lemma massK (n : ℕ) :
    (2:ℝ)^(2*n+3)/2 - (2*n+4) ≤ ∑ k ∈ K n, ((2*n+3).choose k.val : ℝ) := by
  unfold K
  rw [sum_filter_fin (2*n+3+1) (fun m => m % 2 = 0 ∧ 2 ≤ m ∧ m ≤ 2*n)
    (fun m => ((2*n+3).choose m : ℝ))]
  rw [← sum_even (2*n+3) (by omega)]
  have key : ∀ m ∈ Finset.range (2*n+3+1),
      (if m % 2 = 0 then ((2*n+3).choose m : ℝ) else 0)
        ≤ (if (m % 2 = 0 ∧ 2 ≤ m ∧ m ≤ 2*n) then ((2*n+3).choose m : ℝ) else 0)
          + (if m = 0 then (1:ℝ) else 0) + (if m = 2*n+2 then (2*n+3:ℝ) else 0) := by
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases h0 : m = 0
    · subst h0
      simp
    by_cases h1 : m = 2*n+2
    · subst h1
      rw [Nat.choose_succ_self_right]
      have : ¬ (2*n+2 ≤ 2*n) := by omega
      simp [this]
      linarith
    by_cases h2 : m % 2 = 0
    · have : (m % 2 = 0 ∧ 2 ≤ m ∧ m ≤ 2*n) := ⟨h2, by omega, by omega⟩
      simp [this, h0, h1]
    · simp [h2, h0, h1]
  have := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at this
  simp at this
  linarith

lemma massK' (n : ℕ) :
    (2:ℝ)^(2*n+3)/2 - (2*n+4)
      ≤ ∑ k ∈ (K n).image (phi n), ((2*n+3).choose k.val : ℝ) := by
  rw [Finset.sum_image (fun x _ y _ h => (phi n).injective h)]
  have e : ∀ k ∈ K n, ((2*n+3).choose ((phi n) k).val : ℝ) = ((2*n+3).choose (k.val+1) : ℝ) := by
    intro k hk
    rw [phi_val_K n k hk]
  rw [Finset.sum_congr rfl e]
  unfold K
  rw [sum_filter_fin (2*n+3+1) (fun m => m % 2 = 0 ∧ 2 ≤ m ∧ m ≤ 2*n)
    (fun m => ((2*n+3).choose (m+1) : ℝ))]
  rw [← sum_odd_shift (2*n+3) (by omega)]
  have key : ∀ m ∈ Finset.range (2*n+3+1),
      (if (m+1) % 2 = 1 then ((2*n+3).choose (m+1) : ℝ) else 0)
        ≤ (if (m % 2 = 0 ∧ 2 ≤ m ∧ m ≤ 2*n) then ((2*n+3).choose (m+1) : ℝ) else 0)
          + (if m = 0 then (2*n+3:ℝ) else 0) + (if m = 2*n+2 then (1:ℝ) else 0) := by
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases h0 : m = 0
    · subst h0
      simp
    by_cases h1 : m = 2*n+2
    · subst h1
      have : ¬ (2*n+2 ≤ 2*n) := by omega
      have t2 : (2*n+2+1) % 2 = 1 := by omega
      simp [this, t2]
    by_cases h2 : m % 2 = 0
    · have : (m % 2 = 0 ∧ 2 ≤ m ∧ m ≤ 2*n) := ⟨h2, by omega, by omega⟩
      have t2 : (m+1) % 2 = 1 := by omega
      simp [this, h0, h1, t2]
    · have : ¬ ((m+1) % 2 = 1) := by omega
      simp [h2, h0, h1, this]
  have := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at this
  simp at this
  linarith

lemma pow_bound (n : ℕ) (hn : 1 ≤ n) : (1:ℝ)/8 * 2^(2*n+3) < (2:ℝ)^(2*n+3)/2 - (2*n+4) := by
  have h : (1:ℝ) + (n:ℝ) * 3 ≤ (1 + 3)^n := one_add_mul_le_pow (by norm_num) n
  have e : (2:ℝ)^(2*n+3) = 8 * (1+3)^n := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [e]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  generalize ((1:ℝ)+3)^n = P at h ⊢
  linarith

lemma mass_bound (n : ℕ) (hn : 1 ≤ n) (S : ℝ) (h : (2:ℝ)^(2*n+3)/2 - (2*n+4) ≤ S) :
    (1:ℝ)/8 < S / 2^(2*n+3) := by
  have hpos : (0:ℝ) < 2^(2*n+3) := by positivity
  rw [lt_div_iff₀ hpos]
  have := pow_bound n hn
  linarith

end Mo510424

theorem OMA.solution : type_of% @OMA.S_mo_510424.main := by
  refine ⟨1/8, 2, by norm_num, by norm_num, ?_⟩
  refine Set.Infinite.mono ?_ (Set.Ioi_infinite (0:ℕ))
  intro M hM
  have hM0 : 0 < M := hM
  refine ⟨hM0, 2*M+3, 2*M+4, by omega, by omega, Mo510424.phi M, Mo510424.K M, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_image] at hb
    obtain ⟨b, hbK, rfl⟩ := hb
    have h1 := Mo510424.phi_val_K M b hbK
    have h2 := (Mo510424.mem_K M b).1 hbK
    have h3 := (Mo510424.mem_K M _).1 ha
    omega
  · rw [lt_min_iff]
    exact ⟨Mo510424.mass_bound M hM0 _ (by exact_mod_cast Mo510424.massK M),
      Mo510424.mass_bound M hM0 _ (by exact_mod_cast Mo510424.massK' M)⟩
  · intro k hk
    have h1 := Mo510424.phi_val_K M k hk
    have h2 := (Mo510424.mem_K M k).1 hk
    refine ⟨?_, ?_, ?_, -1, -1, by norm_num, by norm_num, by norm_num, ?_⟩
    · have := Mo510424.choose_gt (2*M+3) k.val (by omega) (by omega) (by omega)
      omega
    · rw [h1]
      have := Mo510424.choose_gt (2*M+3) (k.val+1) (by omega) (by omega) (by omega)
      omega
    · rw [h1]
      push_cast
      norm_num
    · have a : (0:ℝ) ≤ (OMA.S_mo_510424.remainder (2*M+3) k.val M (2*M+4) : ℝ) := Nat.cast_nonneg _
      have b : (0:ℝ) ≤ (OMA.S_mo_510424.remainder (2*M+3) ((Mo510424.phi M) k).val M (2*M+4) : ℝ) :=
        Nat.cast_nonneg _
      push_cast
      linarith
