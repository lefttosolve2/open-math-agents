import OMAReductions.R_OeisA105720_conjecture_R1
import Mathlib

private def loop (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if n < (289 - 2 * k) * (289 - 2 * k) then true
    else if n % (289 - 2 * k) = 0 then false
    else loop n k

private def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (decide (n = 2) || decide (n % 2 = 1)) && loop n 144

private lemma loop_iff (n : ℕ) : ∀ k : ℕ, loop n k = true ↔
    ∀ j < k, (289 - 2 * j) * (289 - 2 * j) ≤ n → ¬ (289 - 2 * j) ∣ n
  | 0 => by simp [loop]
  | k + 1 => by
    rw [loop]
    by_cases h1 : n < (289 - 2 * k) * (289 - 2 * k)
    · rw [if_pos h1]
      exact ⟨fun _ j hj hle => by have h2 : 289 - 2 * k ≤ 289 - 2 * j := by omega; have := Nat.mul_le_mul h2 h2; omega, fun _ => rfl⟩
    · rw [if_neg h1]
      by_cases h2 : n % (289 - 2 * k) = 0
      · rw [if_pos h2]
        exact ⟨fun h => absurd h (by simp), fun h => absurd (Nat.dvd_of_mod_eq_zero h2) (h k (Nat.lt_succ_self k) (by omega))⟩
      · rw [if_neg h2, loop_iff n k]
        exact ⟨fun h j hj hle => by rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exact h j hlt hle; exact fun hd => h2 (Nat.mod_eq_zero_of_dvd hd),
          fun h j hj hle => h j (Nat.lt_succ_of_lt hj) hle⟩

private lemma isP_iff (n : ℕ) (hn : n < 84681) : isP n = true ↔ n.Prime := by
  unfold isP
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, loop_iff]
  constructor
  · rintro ⟨⟨h2, hpar⟩, hloop⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    rcases hpar with rfl | hodd
    · have := Nat.mul_le_mul hm2 hm2; omega
    · have hmodd : m % 2 = 1 := by
        by_contra hcon; have : 2 ∣ n := (show 2 ∣ m by omega).trans hdvd; omega
      have hm291 : m < 291 := by
        by_contra hcon; have := Nat.mul_le_mul (show 291 ≤ m by omega) (show 291 ≤ m by omega); omega
      have h3 := hloop ((289 - m) / 2) (by omega)
      rw [show 289 - 2 * ((289 - m) / 2) = m by omega] at h3
      exact h3 hmm hdvd
  · intro hp
    refine ⟨⟨hp.two_le, hp.eq_two_or_odd⟩, fun j hj hle hdvd => ?_⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · omega
    · rw [h] at hle; have := hp.two_le; nlinarith

private def accP (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => accP f lo len + (if isP (lo + len) then f (lo + len) else 0)

private def accChunks (f : ℕ → ℕ) (lo size : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => accChunks f lo size k + accP f (lo + size * k) size

private lemma accP_add (f : ℕ → ℕ) (lo a : ℕ) : ∀ b : ℕ, accP f lo (a + b) = accP f lo a + accP f (lo + a) b
  | 0 => by simp [accP]
  | b + 1 => by rw [← Nat.add_assoc, accP, accP, accP_add f lo a b, Nat.add_assoc lo a b, Nat.add_assoc]

private lemma accChunks_eq (f : ℕ → ℕ) (lo size : ℕ) : ∀ k : ℕ, accChunks f lo size k = accP f lo (size * k)
  | 0 => by simp [accChunks, accP]
  | k + 1 => by rw [accChunks, accChunks_eq f lo size k, Nat.mul_succ, accP_add]

private lemma count_eq : ∀ n : ℕ, n ≤ 84681 → Nat.count Nat.Prime n = accP (fun _ => 1) 0 n
  | 0, _ => by simp [accP]
  | n + 1, hn => by
    rw [Nat.count_succ, accP, count_eq n (by omega), Nat.zero_add]
    congr 1; exact if_congr (isP_iff n (by omega)).symm rfl rfl

private lemma sum_eq (lo : ℕ) : ∀ len : ℕ, lo + len ≤ 84681 →
    ∑ m ∈ (Finset.Ico lo (lo + len)).filter Nat.Prime, m = accP id lo len
  | 0, _ => by simp [accP]
  | len + 1, hlen => by
    have ih := sum_eq lo len (by omega)
    rw [Finset.sum_filter] at ih ⊢
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right lo len), ih, accP]
    congr 1; exact if_congr (isP_iff (lo + len) (by omega)).symm rfl rfl

private lemma sum_nth (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, Nat.nth Nat.Prime i =
      ∑ m ∈ (Finset.Ico (Nat.nth Nat.Prime a) (Nat.nth Nat.Prime b)).filter Nat.Prime, m := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hsplit : (Finset.Ico (Nat.nth Nat.Prime a) (Nat.nth Nat.Prime (b + 1))).filter Nat.Prime =
        (Finset.Ico (Nat.nth Nat.Prime a) (Nat.nth Nat.Prime b)).filter Nat.Prime ∪ {Nat.nth Nat.Prime b} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, hmp⟩
        by_cases hlt : m < Nat.nth Nat.Prime b
        · exact Or.inl ⟨⟨hm1, hlt⟩, hmp⟩
        · right
          have hmk := Nat.nth_count hmp
          have hk1 : Nat.count Nat.Prime m < b + 1 := by
            by_contra hcon; have := hmono.monotone (Nat.le_of_not_lt hcon); rw [hmk] at this; omega
          have hk2 : b ≤ Nat.count Nat.Prime m := by
            by_contra hcon; have := hmono (Nat.lt_of_not_le hcon); rw [hmk] at this; omega
          rw [← show Nat.count Nat.Prime m = b by omega]; exact hmk.symm
      · rintro (⟨⟨hm1, hm2⟩, hmp⟩ | rfl)
        · exact ⟨⟨hm1, lt_trans hm2 (hmono (Nat.lt_succ_self b))⟩, hmp⟩
        · exact ⟨⟨hmono.monotone hb, hmono (Nat.lt_succ_self b)⟩, Nat.prime_nth_prime b⟩
    rw [Finset.sum_Ico_succ_top hb, ih, hsplit, Finset.sum_union, Finset.sum_singleton]
    rw [Finset.disjoint_singleton_right]; simp

private lemma a_eq (n P Q : ℕ) (hn : 0 < n) (hPQ : P ≤ Q) (hQ : Q < 84681)
    (hP : isP P = true) (hQp : isP Q = true)
    (hcP : accP (fun _ => 1) 0 P = n - 1) (hcQ : accP (fun _ => 1) 0 Q = 2 * n) :
    OeisA105720.a n = accP id P (Q - P) := by
  have e1 : Nat.nth Nat.Prime (n - 1) = P := by
    rw [← hcP, ← count_eq P (by omega)]; exact Nat.nth_count ((isP_iff P (by omega)).mp hP)
  have e2 : Nat.nth Nat.Prime (2 * n) = Q := by
    rw [← hcQ, ← count_eq Q (by omega)]; exact Nat.nth_count ((isP_iff Q hQ).mp hQp)
  unfold OeisA105720.a
  rw [if_neg (by omega), sum_nth (n - 1) (2 * n) (by omega), e1, e2]
  simpa only [Nat.add_sub_cancel' hPQ] using sum_eq P (Q - P) (by omega)

theorem OMA.solution : OMA.R_OeisA105720_conjecture_R1.H1 := by
  intro n hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨6, ?_⟩
    rw [a_eq 3 5 17 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide +kernel
  · refine ⟨13, ?_⟩
    rw [a_eq 6 13 41 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide +kernel
  · have c1 : accP (fun _ => 1) 0 38653 = 4071 := by
      rw [show (38653 : ℕ) = 500 * 77 + 153 from rfl, accP_add, ← accChunks_eq]; decide +kernel
    have c2 : accP (fun _ => 1) 38653 44778 = 4073 := by
      rw [show (44778 : ℕ) = 500 * 89 + 278 from rfl, accP_add, ← accChunks_eq]; decide +kernel
    have c3 : accP (fun _ => 1) 0 83431 = 2 * 4072 := by
      rw [show (83431 : ℕ) = 38653 + 44778 from rfl, accP_add, c1, Nat.zero_add, c2]
    refine ⟨15735, ?_⟩
    rw [a_eq 4072 38653 83431 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) c1 c3, show (83431 - 38653 : ℕ) = 500 * 89 + 278 from rfl, accP_add, ← accChunks_eq]
    decide +kernel
