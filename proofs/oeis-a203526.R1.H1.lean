import OMAReductions.R_oeis_a203526_R1

-- Step oeis-a203526.R1.H1: hypothesis H1 of reduction oeis-a203526.R1
-- Credit: @58trgrgy2s-oss
-- For 1 <= n <= 50, d n | v n: the first 51 primes are pinned (kernel certificate for every m < 234),
-- then f is replaced by an explicit table and the 50 divisibilities are checked by the kernel.

namespace OMA.P_oeis_a203526_R1_H1

open OMA.S_oeis_a203526

theorem nth_of_list (P : ℕ → Prop) (L : List ℕ) (B : ℕ) (hs : L.Pairwise (· < ·))
    (hB : ∀ x ∈ L, x < B) (hiff : ∀ m < B, P m ↔ m ∈ L) (i : ℕ) (hi : i < L.length) :
    Nat.nth P i = L[i] := by
  classical
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hx : P (L[i]) := (hiff _ (hB _ hmem)).2 hmem
  have hcount : Nat.count P (L[i]) = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (L[i])).filter P = (L.take i).toFinset := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hm, hp⟩
        have hmL := (hiff m (lt_trans hm (hB _ hmem))).1 hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmL
        rw [List.mem_take_iff_getElem]
        refine ⟨j, by
          refine lt_min ?_ hj
          by_contra hc
          push Not at hc
          rcases Nat.eq_or_lt_of_le hc with h | h
          · subst h; omega
          · exact absurd hm (not_lt.2 (le_of_lt (List.pairwise_iff_getElem.1 hs _ _ hi hj h))), by
          simp⟩
      · intro hm
        rw [List.mem_take_iff_getElem] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        have hjl : j < L.length := lt_of_lt_of_le hj (min_le_right _ _)
        have hji : j < i := lt_of_lt_of_le hj (min_le_left _ _)
        refine ⟨List.pairwise_iff_getElem.1 hs _ _ hjl hi hji, ?_⟩
        exact (hiff _ (hB _ (List.getElem_mem hjl))).2 (List.getElem_mem hjl)
    have hnd : L.Nodup := hs.imp ne_of_lt
    rw [hset, List.card_toFinset, List.Nodup.dedup (hnd.sublist (List.take_sublist _ _)), List.length_take]
    omega
  have h := Nat.nth_count hx
  rw [hcount] at h
  exact h


/-- The first 51 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- `m` has no divisor in `[2, m)`. -/
def noDiv (m : ℕ) : Bool := (List.range m).all (fun e => decide (e < 2) || m % e != 0)

/-- `m` has a divisor in `[2, m)`. -/
def hasDiv (m : ℕ) : Bool := (List.range m).any (fun e => decide (2 ≤ e) && m % e == 0)

theorem prime_of_noDiv {m : ℕ} (h2 : 2 ≤ m) (h : noDiv m = true) : m.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun e he1 he2 hdvd => ?_⟩
  simp only [noDiv, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  rcases h e he2 with h' | h'
  · omega
  · exact h' (Nat.mod_eq_zero_of_dvd hdvd)

theorem not_prime_of_hasDiv {m : ℕ} (h : hasDiv m = true) : ¬ m.Prime := by
  simp only [hasDiv, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨e, he, he2, hmod⟩ := h
  intro hp
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hmod) with h' | h' <;> omega

def cert (m : ℕ) : Bool :=
  if m ∈ L then decide (2 ≤ m) && noDiv m else decide (m < 2) || hasDiv m

theorem cert_all : ∀ m < 234, cert m = true := by decide +kernel

theorem prime_iff (m : ℕ) (hm : m < 234) : m.Prime ↔ m ∈ L := by
  have h := cert_all m hm
  unfold cert at h
  by_cases hL : m ∈ L
  · simp only [hL, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun _ => hL, fun _ => prime_of_noDiv h.1 h.2⟩
  · simp only [hL, if_false, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨fun hp => ?_, fun h' => absurd h' hL⟩
    rcases h with h | h
    · exact absurd hp.two_le (by omega)
    · exact absurd hp (not_prime_of_hasDiv h)

theorem L_sorted : L.Pairwise (· < ·) := by decide +kernel

theorem L_lt : ∀ x ∈ L, x < 234 := by decide +kernel

theorem L_len : L.length = 51 := by decide +kernel

def g (j : ℕ) : ℕ := L.getD j 0

theorem f_eq (j : ℕ) (hj : j ≤ 50) : f j = g j := by
  have hl : j < L.length := by rw [L_len]; omega
  unfold f g
  rw [nth_of_list Nat.Prime L 234 L_sorted L_lt prime_iff j hl, List.getD_eq_getElem _ _ hl]

def V (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k, (g k + g j)

theorem v_eq (n : ℕ) (hn : n ≤ 50) : v n = V n := by
  unfold v V
  refine Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hk
  simp only [Finset.mem_Ico] at hj
  rw [f_eq k (by omega), f_eq j (by omega)]

theorem table : ∀ n < 51, 1 ≤ n → d n ∣ V n := by decide +kernel

end OMA.P_oeis_a203526_R1_H1

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n h1 h2
  rw [OMA.P_oeis_a203526_R1_H1.v_eq n h2]
  exact OMA.P_oeis_a203526_R1_H1.table n (by omega) h1
