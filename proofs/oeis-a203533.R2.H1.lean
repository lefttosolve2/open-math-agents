import OMAReductions.R_oeis_a203533_R2

namespace OeisA203533H1

open Finset OMA.S_oeis_a203533 OMA.R_oeis_a203533_R2

/-! ## Section 1: Binary popcount and exact Legendre formula for v_2(m!) -/

private def pop2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + pop2 ((n + 1) / 2)

private lemma pop2_eq (n : ℕ) : pop2 n = n % 2 + pop2 (n / 2) := by
  cases n with
  | zero => simp [pop2]
  | succ n => rw [pop2]

private lemma pop2_two_mul (k : ℕ) : pop2 (2 * k) = pop2 k := by
  rw [pop2_eq]
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  rw [h1, h2, zero_add]

private lemma pop2_two_mul_add_one (k : ℕ) : pop2 (2 * k + 1) = 1 + pop2 k := by
  rw [pop2_eq]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2]

private lemma pop2_pos {n : ℕ} (hn : 0 < n) : 1 ≤ pop2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [pop2_eq]
    by_cases hodd : n % 2 = 1
    · omega
    · have hdiv : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      have := ih (n / 2) hlt hdiv
      omega

private lemma pop2_le_of_lt_pow : ∀ {k n : ℕ}, n < 2 ^ k → pop2 n ≤ k
  | 0, n, h => by
    have hn : n = 0 := by omega
    subst hn; simp [pop2]
  | k + 1, n, h => by
    rw [pop2_eq]
    have hdiv : n / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have := pop2_le_of_lt_pow hdiv
    omega

private lemma pop2_even_le_of_lt_pow {k n : ℕ} (he : n % 2 = 0) (h : n < 2 ^ (k + 1)) :
    pop2 n ≤ k := by
  rw [pop2_eq, he, zero_add]
  have hdiv : n / 2 < 2 ^ k := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  exact pop2_le_of_lt_pow hdiv

private lemma v2_succ_add_pop2 (m : ℕ) :
    (m + 1).factorization 2 + pop2 (m + 1) = pop2 m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m % 2 = 0
    · set k := m / 2
      have hm : m = 2 * k := by omega
      rw [hm, pop2_two_mul_add_one, pop2_two_mul]
      have hndvd : ¬ 2 ∣ (2 * k + 1) := by omega
      have hfz : (2 * k + 1).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      rw [hfz]
      omega
    · set k := m / 2
      have hm : m = 2 * k + 1 := by omega
      have hsucc : m + 1 = 2 * (k + 1) := by omega
      rw [hsucc, pop2_two_mul, hm, pop2_two_mul_add_one]
      have hfm : (2 * (k + 1)).factorization 2 = 1 + (k + 1).factorization 2 := by
        rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (Nat.succ_ne_zero k),
            Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
      rw [hfm]
      have hlt : k < m := by omega
      have := ih k hlt
      omega

private lemma v2_factorial_add_pop2 (m : ℕ) :
    (Nat.factorial m).factorization 2 + pop2 m = m := by
  induction m with
  | zero => simp [pop2]
  | succ m ih =>
    rw [Nat.factorial_succ,
        Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
        Finsupp.add_apply]
    have hstep := v2_succ_add_pop2 m
    simp only [Nat.succ_eq_add_one] at *
    omega

private lemma sum_Icc_v2_eq (a b : ℕ) (hab : a ≤ b) :
    (∑ x ∈ Icc (a + 1) b, x.factorization 2) + (Nat.factorial a).factorization 2 =
      (Nat.factorial b).factorization 2 := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h
      have hempty : Icc (b + 1 + 1) (b + 1) = ∅ := by
        ext x; simp
      rw [hempty, sum_empty, zero_add]
    · have hab' : a ≤ b := by omega
      have hsplit : Icc (a + 1) (b + 1) = insert (b + 1) (Icc (a + 1) b) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnotmem : b + 1 ∉ Icc (a + 1) b := by simp
      rw [hsplit, sum_insert hnotmem, Nat.factorial_succ,
          Nat.factorization_mul (Nat.succ_ne_zero b) (Nat.factorial_ne_zero b),
          Finsupp.add_apply]
      have := ih hab'
      simp only [Nat.succ_eq_add_one] at *
      omega

private lemma sum_Icc_v2_pop2 (a b : ℕ) (hab : a ≤ b) :
    (∑ x ∈ Icc (a + 1) b, x.factorization 2) + pop2 b = (b - a) + pop2 a := by
  have h1 := sum_Icc_v2_eq a b hab
  have h2 := v2_factorial_add_pop2 a
  have h3 := v2_factorial_add_pop2 b
  omega

private lemma sum_erase_add_v2_le {N q : ℕ} (h4 : 4 ≤ q) (hqN : q ≤ N) (hodd : q % 2 = 1) :
    (∑ a ∈ (Icc 4 N).erase q, (a + q).factorization 2) + 2 ≤ (N - 3) + pop2 (3 + q) := by
  have hqmem : q ∈ Icc 4 N := mem_Icc.mpr ⟨h4, hqN⟩
  have hadd : (∑ a ∈ (Icc 4 N).erase q, (a + q).factorization 2) + (q + q).factorization 2 =
      ∑ a ∈ Icc 4 N, (a + q).factorization 2 := sum_erase_add _ _ hqmem
  have hqq : (q + q).factorization 2 = 1 := by
    have h2q : q + q = 2 * q := by omega
    rw [h2q, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by omega : q ≠ 0),
        Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
    have hndvd : ¬ 2 ∣ q := by omega
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  have himg : (Icc 4 N).image (fun a => a + q) = Icc (4 + q) (N + q) := by
    ext x
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨x - q, ⟨by omega, by omega⟩, by omega⟩
  have hsum_shift : ∑ a ∈ Icc 4 N, (a + q).factorization 2 =
      ∑ x ∈ Icc ((3 + q) + 1) (N + q), x.factorization 2 := by
    have h4q : (3 + q) + 1 = 4 + q := by omega
    rw [h4q, ← himg, sum_image]
    intro a _ b _ hab; dsimp only at hab; omega
  have hleg := sum_Icc_v2_pop2 (3 + q) (N + q) (by omega)
  have hpos : 1 ≤ pop2 (N + q) := pop2_pos (by omega)
  omega

/-! ## Section 2: Pair sums, composite set S = I \ Q, and exact inclusion-exclusion -/

private def pairV2 (A : Finset ℕ) : ℕ :=
  ∑ b ∈ A, ∑ a ∈ A.filter (fun a => a < b), (a + b).factorization 2

private def pairSym (A : Finset ℕ) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ A.erase a, (a + b).factorization 2

private lemma pairSym_eq_two_mul_pairV2 (A : Finset ℕ) : pairSym A = 2 * pairV2 A := by
  unfold pairSym pairV2
  have hsplit : ∀ a ∈ A,
      ∑ b ∈ A.erase a, (a + b).factorization 2 =
        (∑ b ∈ A.filter (fun b => b < a), (a + b).factorization 2) +
        (∑ b ∈ A.filter (fun b => a < b), (a + b).factorization 2) := by
    intro a _
    have hU : A.erase a = A.filter (fun b => b < a) ∪ A.filter (fun b => a < b) := by
      ext b
      simp only [mem_erase, mem_union, mem_filter]
      constructor
      · intro ⟨hne, hb⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hb, h⟩
        · exact Or.inr ⟨hb, h⟩
      · rintro (⟨hb, h⟩ | ⟨hb, h⟩) <;> exact ⟨by omega, hb⟩
    have hD : Disjoint (A.filter (fun b => b < a)) (A.filter (fun b => a < b)) := by
      rw [Finset.disjoint_left]
      intro b h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
    rw [hU, sum_union hD]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have h1 : (∑ a ∈ A, ∑ b ∈ A.filter (fun b => b < a), (a + b).factorization 2) =
      ∑ b ∈ A, ∑ a ∈ A.filter (fun a => a < b), (a + b).factorization 2 := by
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [Nat.add_comm]
  have h2 : (∑ a ∈ A, ∑ b ∈ A.filter (fun b => a < b), (a + b).factorization 2) =
      ∑ b ∈ A, ∑ a ∈ A.filter (fun a => a < b), (a + b).factorization 2 := by
    simp_rw [sum_filter]
    rw [sum_comm]
  rw [h1, h2]
  omega

private lemma composites_eq_image (n : ℕ) (hn : 1 ≤ n) :
    (Icc 4 (c n)).filter (fun m => ¬ m.Prime) = (Icc 1 n).image c := by
  ext m
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h4, hle⟩, hnp⟩
    have hcomp : 1 < m ∧ ¬ m.Prime := ⟨by omega, hnp⟩
    let k := Nat.count (fun x : ℕ => 1 < x ∧ ¬ x.Prime) m
    have heq : c (k + 1) = m := by
      simpa [c, k] using Nat.nth_count hcomp
    have hk_le : k + 1 ≤ n := by
      by_contra hgt
      have hlt : n < k + 1 := by omega
      have := (c_lt hn (by omega : 1 ≤ k + 1)).mpr hlt
      omega
    exact ⟨k + 1, ⟨by omega, hk_le⟩, heq⟩
  · rintro ⟨i, ⟨hi1, hin⟩, rfl⟩
    have hmem := Nat.nth_mem_of_infinite infinite_composites (i - 1)
    change 1 < c i ∧ ¬ (c i).Prime at hmem
    have hle : c i ≤ c n := by
      rcases eq_or_lt_of_le hin with rfl | hlt
      · exact le_rfl
      · exact ((c_lt hi1 hn).mpr hlt).le
    exact ⟨⟨c_ge_four i, hle⟩, hmem.2⟩

private lemma composites_card (n : ℕ) (hn : 1 ≤ n) :
    ((Icc 4 (c n)).filter (fun m => ¬ m.Prime)).card = n := by
  rw [composites_eq_image n hn, card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rcases lt_trichotomy i j with h | h | h
    · have := (c_lt hi1 hj1).mpr h; omega
    · exact h
    · have := (c_lt hj1 hi1).mpr h; omega

private lemma v_factorization_two (n : ℕ) (hn : 1 ≤ n) :
    (v n).factorization 2 = pairV2 ((Icc 4 (c n)).filter (fun m => ¬ m.Prime)) := by
  have hnz : ∀ i j : ℕ, c i + c j ≠ 0 := fun i j => by have := c_ge_four i; omega
  unfold v pairV2
  rw [Nat.factorization_prod_apply (fun j _ => prod_ne_zero_iff.mpr fun i _ => hnz i j)]
  have hinner : ∀ j ∈ Icc 1 n,
      (∏ i ∈ Ico 1 j, (c i + c j)).factorization 2 =
        ∑ i ∈ Ico 1 j, (c i + c j).factorization 2 := fun j _ =>
    Nat.factorization_prod_apply (fun i _ => hnz i j)
  rw [sum_congr rfl hinner, composites_eq_image n hn]
  have hinj : Set.InjOn c (Icc 1 n : Set ℕ) := by
    intro i hi j hj hij
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rcases lt_trichotomy i j with h | h | h
    · have := (c_lt hi1 hj1).mpr h; omega
    · exact h
    · have := (c_lt hj1 hi1).mpr h; omega
  rw [sum_image hinj]
  refine sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hjn : j ≤ n := (mem_Icc.mp hj).2
  have hfilt : ((Icc 1 n).image c).filter (fun a => a < c j) = (Ico 1 j).image c := by
    ext a
    simp only [mem_filter, mem_image, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨i, ⟨hi1, _⟩, rfl⟩, hlt⟩
      exact ⟨i, ⟨hi1, (c_lt hi1 hj1).mp hlt⟩, rfl⟩
    · rintro ⟨i, ⟨hi1, hij⟩, rfl⟩
      exact ⟨⟨i, ⟨hi1, by omega⟩, rfl⟩, (c_lt hi1 hj1).mpr hij⟩
  rw [hfilt, sum_image]
  intro i hi k hk hik
  have hi2 := (mem_Ico.mp hi).2
  have hk2 := (mem_Ico.mp hk).2
  exact hinj (mem_Icc.mpr ⟨(mem_Ico.mp hi).1, by omega⟩)
    (mem_Icc.mpr ⟨(mem_Ico.mp hk).1, by omega⟩) hik

private lemma pairSym_union_eq {S Q : Finset ℕ} (hdisj : Disjoint S Q) :
    pairSym S + 2 * (∑ q ∈ Q, ∑ a ∈ (S ∪ Q).erase q, (a + q).factorization 2) =
      pairSym (S ∪ Q) + pairSym Q := by
  unfold pairSym
  have hU_S : ∀ s ∈ S, (S ∪ Q).erase s = S.erase s ∪ Q := by
    intro s hs
    ext x
    simp only [mem_erase, mem_union]
    have hnotQ : s ∉ Q := Finset.disjoint_left.mp hdisj hs
    constructor
    · rintro ⟨hne, hx | hx⟩
      · exact Or.inl ⟨hne, hx⟩
      · exact Or.inr hx
    · rintro (⟨hne, hx⟩ | hx)
      · exact ⟨hne, Or.inl hx⟩
      · exact ⟨fun h => hnotQ (h ▸ hx), Or.inr hx⟩
  have hU_Q : ∀ q ∈ Q, (S ∪ Q).erase q = S ∪ Q.erase q := by
    intro q hq
    ext x
    simp only [mem_erase, mem_union]
    have hnotS : q ∉ S := Finset.disjoint_right.mp hdisj hq
    constructor
    · rintro ⟨hne, hx | hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hne, hx⟩
    · rintro (hx | ⟨hne, hx⟩)
      · exact ⟨fun h => hnotS (h ▸ hx), Or.inl hx⟩
      · exact ⟨hne, Or.inr hx⟩
  have hT2 : (∑ q ∈ Q, ∑ a ∈ (S ∪ Q).erase q, (a + q).factorization 2) =
      (∑ q ∈ Q, ∑ s ∈ S, (s + q).factorization 2) +
      (∑ q ∈ Q, ∑ b ∈ Q.erase q, (q + b).factorization 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rw [hU_Q q hq, sum_union (hdisj.mono_right (erase_subset q Q))]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [Nat.add_comm]
  have hI : (∑ a ∈ S ∪ Q, ∑ b ∈ (S ∪ Q).erase a, (a + b).factorization 2) =
      (∑ s ∈ S, ∑ b ∈ S.erase s, (s + b).factorization 2) +
      (∑ s ∈ S, ∑ q ∈ Q, (s + q).factorization 2) +
      ((∑ q ∈ Q, ∑ s ∈ S, (s + q).factorization 2) +
       (∑ q ∈ Q, ∑ b ∈ Q.erase q, (q + b).factorization 2)) := by
    rw [sum_union hdisj]
    congr 1
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      rw [hU_S s hs, sum_union (hdisj.mono_left (erase_subset s S))]
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun q hq => ?_
      rw [hU_Q q hq, sum_union (hdisj.mono_right (erase_subset q Q))]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      rw [Nat.add_comm]
  have hcross : (∑ s ∈ S, ∑ q ∈ Q, (s + q).factorization 2) =
      ∑ q ∈ Q, ∑ s ∈ S, (s + q).factorization 2 := sum_comm
  rw [hT2, hI, hcross]
  omega

private lemma pairSym_Q_ge {Q : Finset ℕ} (hodd : ∀ q ∈ Q, q % 2 = 1) :
    Q.card * (Q.card - 1) ≤ pairSym Q := by
  unfold pairSym
  calc
    Q.card * (Q.card - 1) = ∑ q ∈ Q, (Q.erase q).card := by
      rw [sum_congr rfl (fun q hq => card_erase_of_mem hq), sum_const, smul_eq_mul]
    _ = ∑ q ∈ Q, ∑ _b ∈ Q.erase q, 1 := by simp
    _ ≤ ∑ q ∈ Q, ∑ b ∈ Q.erase q, (q + b).factorization 2 := by
      refine sum_le_sum fun q hq => sum_le_sum fun b hb => ?_
      have hbq : b ∈ Q := mem_of_mem_erase hb
      have h1 : q % 2 = 1 := hodd q hq
      have h2 : b % 2 = 1 := hodd b hbq
      have hdvd : 2 ∣ q + b := by omega
      have hne : q + b ≠ 0 := by omega
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hne).mp hdvd

private lemma sf_v2_split {n M : ℕ} (hn : 1 ≤ n) (hM : n ≤ M) :
    (sf (M - 1)).factorization 2 =
      (sf (n - 1)).factorization 2 + ∑ j ∈ Ico n M, (Nat.factorial j).factorization 2 := by
  unfold sf
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M), Nat.sub_add_cancel hn,
      Nat.factorization_prod_apply (fun j _ => Nat.factorial_ne_zero j),
      Nat.factorization_prod_apply (fun j _ => Nat.factorial_ne_zero j)]
  have hU : range M = range n ∪ Ico n M := by
    ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  have hD : Disjoint (range n) (Ico n M) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
  rw [hU, sum_union hD]

private lemma two_mul_sum_Ico (n P : ℕ) :
    2 * (∑ j ∈ Ico n (n + P), j) = 2 * P * n + P * (P - 1) := by
  induction P with
  | zero => simp
  | succ P ih =>
    have hsplit : Ico n (n + (P + 1)) = insert (n + P) (Ico n (n + P)) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    have hnm : n + P ∉ Ico n (n + P) := by simp
    rw [hsplit, sum_insert hnm, mul_add, ih]
    cases P with
    | zero => simp
    | succ k =>
      have : k + 1 + 1 - 1 = k + 1 := by omega
      have : k + 1 - 1 = k := by omega
      nlinarith

/-! ## Section 3: Interval excess pairSym (Icc 4 (M+3)) vs 2 * v_2(sf(M-1)) -/

private def excess (M : ℕ) : ℕ :=
  ∑ k ∈ Icc 2 (Nat.log 2 M), (2 ^ k - 2) * (M / 2 ^ k)

private def cntMod (M d : ℕ) (u : ZMod d) : ℕ :=
  ((Icc 4 (M + 3)).filter (fun a : ℕ => (a : ZMod d) = u)).card

private lemma card_block_mod {a d : ℕ} (hd : 0 < d) (u : ZMod d) :
    ((Ico a (a + d)).filter (fun x : ℕ => (x : ZMod d) = u)).card = 1 := by
  haveI : NeZero d := ⟨by omega⟩
  set f : ℕ → ZMod d := fun x => (x : ZMod d)
  have hinj : Set.InjOn f (Ico a (a + d) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := mem_Ico.mp hx
    have hy' := mem_Ico.mp hy
    have hmod : x % d = y % d := (ZMod.natCast_eq_natCast_iff' x y d).mp hxy
    have h1 := Nat.div_add_mod x d
    have h2 := Nat.div_add_mod y d
    have hdiv : x / d = y / d := by nlinarith
    nlinarith
  have himg_card : ((Ico a (a + d)).image f).card = d := by
    rw [card_image_of_injOn hinj, Nat.card_Ico]; omega
  have himg_univ : (Ico a (a + d)).image f = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [himg_card, card_univ, ZMod.card]
  have hu : u ∈ (Ico a (a + d)).image f := himg_univ ▸ mem_univ u
  rcases mem_image.mp hu with ⟨x0, hx0, rfl⟩
  have hfilt : (Ico a (a + d)).filter (fun x : ℕ => (x : ZMod d) = f x0) = ({x0} : Finset ℕ) := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, heq⟩; exact hinj hx hx0 heq
    · rintro rfl; exact ⟨hx0, rfl⟩
  rw [hfilt, card_singleton]

private lemma cntMod_bounds (M d : ℕ) (hd : 0 < d) (u : ZMod d) :
    M / d ≤ cntMod M d u ∧ cntMod M d u ≤ M / d + 1 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    unfold cntMod
    by_cases hMd : M < d
    · have hq : M / d = 0 := Nat.div_eq_of_lt hMd
      rw [hq]
      refine ⟨Nat.zero_le _, ?_⟩
      apply card_le_one.mpr
      intro x hx y hy
      have hx' := mem_Icc.mp (mem_filter.mp hx).1
      have hy' := mem_Icc.mp (mem_filter.mp hy).1
      have hmod : x % d = y % d :=
        (ZMod.natCast_eq_natCast_iff' x y d).mp ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      rcases le_total x y with hxy | hyx
      · have hdvd : d ∣ (y - x) := (Nat.modEq_iff_dvd' hxy).mp hmod
        rcases hdvd with ⟨t, ht⟩
        rcases eq_or_ne t 0 with rfl | ht0
        · omega
        · have : d ≤ d * t := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero ht0)
          omega
      · have hdvd : d ∣ (x - y) := (Nat.modEq_iff_dvd' hyx).mp hmod.symm
        rcases hdvd with ⟨t, ht⟩
        rcases eq_or_ne t 0 with rfl | ht0
        · omega
        · have : d ≤ d * t := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero ht0)
          omega
    · have hge : d ≤ M := by omega
      set M' := M - d
      have hU : Icc 4 (M + 3) = Icc 4 (M' + 3) ∪ Ico (M' + 4) (M' + 4 + d) := by
        ext x; simp only [mem_Icc, mem_union, mem_Ico]; omega
      have hD : Disjoint (Icc 4 (M' + 3)) (Ico (M' + 4) (M' + 4 + d)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (mem_Icc.mp h1).2; have := (mem_Ico.mp h2).1; omega
      rw [hU, filter_union, card_union_of_disjoint (hD.mono (filter_subset _ _) (filter_subset _ _)),
          card_block_mod hd u]
      have hdiv : M / d = M' / d + 1 := by
        have hM_eq : M = M' + d := by omega
        rw [hM_eq, Nat.add_div_right _ hd]
      have hIH := ih M' (by omega)
      unfold cntMod at hIH
      omega

private lemma cntMod_at_top (M d : ℕ) (hd : 0 < d) :
    cntMod M d ((M + 4 : ℕ) : ZMod d) = M / d := by
  unfold cntMod
  have hbij : (Icc 4 (M + 3)).filter (fun a : ℕ => (a : ZMod d) = ((M + 4 : ℕ) : ZMod d)) =
      ((Icc 1 (M / d)).image (fun t : ℕ => M + 4 - d * t) : Finset ℕ) := by
    ext a
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨ha4, haM⟩, hmod⟩
      have hm : a % d = (M + 4) % d := (ZMod.natCast_eq_natCast_iff' a (M + 4) d).mp hmod
      have hdvd : d ∣ (M + 4 - a) := (Nat.modEq_iff_dvd' (by omega)).mp hm
      rcases hdvd with ⟨t, ht⟩
      have ht1 : 1 ≤ t := by
        by_contra h
        have ht0 : t = 0 := by omega
        rw [ht0, mul_zero] at ht
        omega
      have ht2 : t ≤ M / d := by
        have : d * t ≤ M := by omega
        exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact this)
      exact ⟨t, ⟨ht1, ht2⟩, by omega⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hdt : d * t ≤ M := by
        have := (Nat.le_div_iff_mul_le hd).mp ht2
        linarith
      have hdt1 : 1 ≤ d * t := Nat.mul_pos hd ht1
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [ZMod.natCast_eq_natCast_iff']
      have : (M + 4 - d * t) + d * t = M + 4 := by omega
      have h1 : ((M + 4 - d * t) + d * t) % d = (M + 4 - d * t) % d := Nat.add_mul_mod_self_left _ _ _
      rw [this] at h1
      exact h1.symm
  rw [hbij, card_image_of_injOn]
  · simp
  · intro t1 ht1 t2 ht2 heq
    dsimp only at heq
    have h1 : d * t1 ≤ M := by
      have := (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp ht1).2; linarith
    have h2 : d * t2 ≤ M := by
      have := (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp ht2).2; linarith
    have : d * t1 = d * t2 := by omega
    exact Nat.eq_of_mul_eq_mul_left hd this

private lemma two_mul_sum_div_eq_cntMod (M d : ℕ) [NeZero d] :
    2 * (∑ j ∈ range M, j / d) = ∑ u : ZMod d, cntMod M d u * (cntMod M d u - 1) := by
  have hd : 0 < d := NeZero.pos d
  induction M with
  | zero =>
    have hempty : Icc 4 (0 + 3) = ∅ := by ext x; simp
    simp [cntMod, hempty]
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih]
    set u0 : ZMod d := ((M + 4 : ℕ) : ZMod d)
    have hstep : ∀ u : ZMod d,
        cntMod (M + 1) d u = cntMod M d u + if u = u0 then 1 else 0 := by
      intro u
      unfold cntMod
      have hins : Icc 4 (M + 1 + 3) = insert (M + 4) (Icc 4 (M + 3)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnm : M + 4 ∉ Icc 4 (M + 3) := by simp
      rw [hins, filter_insert]
      by_cases hu : u = u0
      · subst hu
        rw [if_pos rfl, if_pos rfl, card_insert_of_notMem (fun h => hnm (mem_filter.mp h).1)]
      · have hne : u0 ≠ u := Ne.symm hu
        rw [if_neg hne, if_neg hu, add_zero]
    have hterm : ∀ u : ZMod d,
        cntMod (M + 1) d u * (cntMod (M + 1) d u - 1) =
          cntMod M d u * (cntMod M d u - 1) + if u = u0 then 2 * cntMod M d u0 else 0 := by
      intro u
      rw [hstep u]
      by_cases hu : u = u0
      · subst hu
        rw [if_pos rfl, if_pos rfl]
        cases cntMod M d u0 with
        | zero => simp
        | succ c => simp; ring
      · rw [if_neg hu, if_neg hu, add_zero, add_zero]
    rw [sum_congr rfl (fun u _ => hterm u), sum_add_distrib, sum_ite_eq', if_pos (mem_univ u0),
        cntMod_at_top M d hd]

private lemma levelSum_eq_cntMod (M d : ℕ) [NeZero d] :
    (∑ a ∈ Icc 4 (M + 3), ((Icc 4 (M + 3)).erase a |>.filter (fun b => d ∣ a + b)).card) =
      ∑ u : ZMod d, if u = -u then cntMod M d u * (cntMod M d u - 1) else cntMod M d u * cntMod M d (-u) := by
  set I := Icc 4 (M + 3)
  have hpart := sum_fiberwise_of_maps_to (s := I) (t := (univ : Finset (ZMod d)))
    (g := fun a : ℕ => (a : ZMod d))
    (f := fun a => ((I.erase a).filter (fun b => d ∣ a + b)).card)
    (fun _ _ => mem_univ _)
  rw [← hpart]
  refine sum_congr rfl fun u _ => ?_
  have hconst : ∀ a ∈ I.filter (fun a : ℕ => (a : ZMod d) = u),
      ((I.erase a).filter (fun b => d ∣ a + b)).card =
        if u = -u then cntMod M d u - 1 else cntMod M d (-u) := by
    intro a ha
    have haI : a ∈ I := (mem_filter.mp ha).1
    have hau : (a : ZMod d) = u := (mem_filter.mp ha).2
    have hiff : ∀ b : ℕ, d ∣ a + b ↔ (b : ZMod d) = -u := by
      intro b
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hau]
      constructor
      · intro h; exact eq_neg_of_add_eq_zero_right h
      · intro h; rw [h, add_neg_cancel]
    have hfilt_eq : (I.erase a).filter (fun b => d ∣ a + b) =
        (I.filter (fun b : ℕ => (b : ZMod d) = -u)).erase a := by
      ext b
      simp only [mem_filter, mem_erase, hiff]
      tauto
    rw [hfilt_eq]
    by_cases hself : u = -u
    · rw [if_pos hself, ← hself]
      have hmem : a ∈ I.filter (fun b : ℕ => (b : ZMod d) = u) := mem_filter.mpr ⟨haI, hau⟩
      exact card_erase_of_mem hmem
    · rw [if_neg hself]
      have hnm : a ∉ I.filter (fun b : ℕ => (b : ZMod d) = -u) := by
        intro h; exact hself (hau.symm.trans (mem_filter.mp h).2)
      rw [erase_eq_of_notMem hnm]
      rfl
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  change cntMod M d u * (if u = -u then cntMod M d u - 1 else cntMod M d (-u)) = _
  split_ifs <;> rfl

private lemma card_neg_eq_self_pow_two (k : ℕ) (hk : 1 ≤ k) :
    (univ.filter (fun u : ZMod (2 ^ k) => u = -u)).card = 2 := by
  have hpos : 0 < 2 ^ k := by positivity
  haveI : NeZero (2 ^ k) := ⟨by omega⟩
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ, mul_comm]
  set half : ZMod (2 ^ k) := ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
  have hne : (0 : ZMod (2 ^ k)) ≠ half := by
    intro h
    have hv := congr_arg ZMod.val h
    have hlt : 2 ^ (k - 1) < 2 ^ k := by omega
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt hlt] at hv
    have : 0 < 2 ^ (k - 1) := by positivity
    omega
  have hset : univ.filter (fun u : ZMod (2 ^ k) => u = -u) = {0, half} := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hu
      have h2u : (2 * u.val : ℕ) % (2 ^ k) = 0 := by
        have h0 : ((2 * u.val : ℕ) : ZMod (2 ^ k)) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val, two_mul]
          exact eq_neg_iff_add_eq_zero.mp hu
        exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      have hlt : u.val < 2 ^ k := u.val_lt
      have hval : u.val = 0 ∨ u.val = 2 ^ (k - 1) := by
        have hdvd : 2 ^ k ∣ 2 * u.val := Nat.dvd_of_mod_eq_zero h2u
        rcases hdvd with ⟨q, hq⟩
        have hq_lt : q < 2 := by nlinarith
        have hq_cases : q = 0 ∨ q = 1 := by omega
        rcases hq_cases with rfl | rfl
        · left; omega
        · right; omega
      rcases hval with h0 | hh
      · left; exact ZMod.val_injective _ (by rw [h0, ZMod.val_zero])
      · right; exact ZMod.val_injective _ (by
          rw [hh, ZMod.val_natCast_of_lt (by omega : 2 ^ (k - 1) < 2 ^ k)])
    · rintro (rfl | rfl)
      · simp
      · apply eq_neg_iff_add_eq_zero.mpr
        change ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) + ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = 0
        rw [← Nat.cast_add, show 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k by omega, ZMod.natCast_self]
  rw [hset, card_pair hne]

private lemma opp_pair_gain (q x y : ℕ) (hx1 : q ≤ x) (hx2 : x ≤ q + 1)
    (hy1 : q ≤ y) (hy2 : y ≤ q + 1) :
    x * (x - 1) + y * (y - 1) + 2 * q ≤ 2 * (x * y) := by
  have hx : x = q ∨ x = q + 1 := by omega
  have hy : y = q ∨ y = q + 1 := by omega
  cases q with
  | zero =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  | succ m =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      (simp only [Nat.add_sub_cancel]; nlinarith)

private lemma levelSum_ge_pow_two (M k : ℕ) (hk : 1 ≤ k) :
    2 * (∑ j ∈ range M, j / 2 ^ k) + (2 ^ k - 2) * (M / 2 ^ k) ≤
      ∑ a ∈ Icc 4 (M + 3), ((Icc 4 (M + 3)).erase a |>.filter (fun b => 2 ^ k ∣ a + b)).card := by
  have hd : 0 < 2 ^ k := by positivity
  haveI : NeZero (2 ^ k) := ⟨by omega⟩
  rw [two_mul_sum_div_eq_cntMod M (2 ^ k), levelSum_eq_cntMod M (2 ^ k)]
  set f : ZMod (2 ^ k) → ℕ := fun u =>
    if u = -u then cntMod M (2 ^ k) u * (cntMod M (2 ^ k) u - 1)
    else cntMod M (2 ^ k) u * cntMod M (2 ^ k) (-u)
  set g : ZMod (2 ^ k) → ℕ := fun u => cntMod M (2 ^ k) u * (cntMod M (2 ^ k) u - 1)
  have hf_neg : ∑ u : ZMod (2 ^ k), f (-u) = ∑ u : ZMod (2 ^ k), f u :=
    Fintype.sum_equiv (Equiv.neg _) _ f (fun _ => rfl)
  have hg_neg : ∑ u : ZMod (2 ^ k), g (-u) = ∑ u : ZMod (2 ^ k), g u :=
    Fintype.sum_equiv (Equiv.neg _) _ g (fun _ => rfl)
  have hpt : ∀ u : ZMod (2 ^ k),
      (g u + g (-u)) + (if u = -u then 0 else 2 * (M / 2 ^ k)) ≤ f u + f (-u) := by
    intro u
    by_cases hu : u = -u
    · have hnu : -u = -(-u) := by rw [neg_neg]; exact hu.symm
      dsimp only [f, g]
      rw [if_pos hu, if_pos hu, if_pos hnu, add_zero]
    · have hnu : -u ≠ -(-u) := by rw [neg_neg]; exact Ne.symm hu
      dsimp only [f, g]
      rw [if_neg hu, if_neg hu, if_neg hnu, neg_neg]
      have hx := cntMod_bounds M (2 ^ k) hd u
      have hy := cntMod_bounds M (2 ^ k) hd (-u)
      have hgain := opp_pair_gain (M / 2 ^ k) (cntMod M (2 ^ k) u) (cntMod M (2 ^ k) (-u))
        hx.1 hx.2 hy.1 hy.2
      linarith
  have hsum := sum_le_sum (s := (univ : Finset (ZMod (2 ^ k)))) (fun u _ => hpt u)
  simp only [sum_add_distrib, hf_neg, hg_neg] at hsum
  have hite : (∑ u : ZMod (2 ^ k), if u = -u then 0 else 2 * (M / 2 ^ k)) =
      (2 ^ k - 2) * (2 * (M / 2 ^ k)) := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul]
    congr 1
    have hcompl : (univ.filter (fun u : ZMod (2 ^ k) => ¬ u = -u)).card +
        (univ.filter (fun u : ZMod (2 ^ k) => u = -u)).card = (univ : Finset (ZMod (2 ^ k))).card := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext u; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro u h1 h2
        exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [card_neg_eq_self_pow_two k hk, card_univ, ZMod.card] at hcompl
    omega
  have hite' : (2 ^ k - 2) * (2 * (M / 2 ^ k)) = 2 * ((2 ^ k - 2) * (M / 2 ^ k)) := by ring
  rw [hite, hite'] at hsum
  linarith

private lemma pairSym_Icc_ge (M : ℕ) (hM : 1 ≤ M) :
    2 * (sf (M - 1)).factorization 2 + excess M ≤ pairSym (Icc 4 (M + 3)) := by
  rw [denominator_levels hM Nat.prime_two, mul_sum]
  set I := Icc 4 (M + 3)
  have hnum : ∑ k ∈ Ico 1 (M + 1),
      ∑ a ∈ I, ((I.erase a).filter (fun b => 2 ^ k ∣ a + b)).card ≤ pairSym I := by
    unfold pairSym
    rw [sum_comm]
    apply sum_le_sum
    intro a ha
    have ha4 : 4 ≤ a := (mem_Icc.mp ha).1
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro b hb
    have hnz : a + b ≠ 0 := by omega
    rw [← card_filter, Nat.factorization_eq_card_pow_dvd (a + b) Nat.prime_two]
    apply card_le_card
    intro k hk
    obtain ⟨hm, hd⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hm).1,
      Nat.lt_of_pow_dvd_right hnz Nat.prime_two.two_le hd⟩, hd⟩
  apply le_trans _ hnum
  have hsub : Icc 2 (Nat.log 2 M) ⊆ Ico 1 (M + 1) := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hk2 := (mem_Icc.mp hk).2
    have hlog : Nat.log 2 M ≤ M := Nat.log_le_self 2 M
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hex_eq : excess M = ∑ k ∈ Ico 1 (M + 1),
      if k ∈ Icc 2 (Nat.log 2 M) then (2 ^ k - 2) * (M / 2 ^ k) else 0 := by
    unfold excess
    rw [sum_ite_mem, inter_eq_right.mpr hsub]
  rw [hex_eq, ← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
  by_cases hmem : k ∈ Icc 2 (Nat.log 2 M)
  · rw [if_pos hmem]
    exact levelSum_ge_pow_two M k hk1
  · rw [if_neg hmem, add_zero]
    exact le_trans (Nat.le_add_right _ _) (levelSum_ge_pow_two M k hk1)

/-! ## Section 4: Lower bound on excess(M) and master combinatorial reductions -/

private lemma add_two_le_pow_two (L : ℕ) (hL : 2 ≤ L) : L + 2 ≤ 2 ^ L := by
  induction L with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; decide
    · have := ih (by omega)
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega

private lemma sum_pow_two_sub_one (L : ℕ) (hL : 2 ≤ L) :
    ∑ k ∈ Icc 2 (L - 1), (2 ^ k - 1) = 2 ^ L - L - 2 := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases hL1 : L = 1
    · subst hL1
      have hempty : Icc 2 (1 + 1 - 1) = ∅ := by ext x; simp
      rw [hempty, sum_empty]; decide
    · have hL2 : 2 ≤ L := by omega
      have hIcc : Icc 2 L = insert L (Icc 2 (L - 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnm : L ∉ Icc 2 (L - 1) := by simp; omega
      have hsub1 : L + 1 - 1 = L := by omega
      rw [hsub1, hIcc, sum_insert hnm, ih hL2]
      have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
      have hge : L + 2 ≤ 2 ^ L := add_two_le_pow_two L hL2
      omega

private lemma sum_pow_two_sub_le (L : ℕ) (hL : 2 ≤ L) :
    (∑ k ∈ Icc 2 L, 2 ^ (L - k)) + 1 ≤ 2 ^ L / 2 := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases hL1 : L = 1
    · subst hL1; decide
    · have hL2 : 2 ≤ L := by omega
      have hIH := ih hL2
      have hsplit : Icc 2 (L + 1) = insert (L + 1) (Icc 2 L) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnm : L + 1 ∉ Icc 2 L := by simp
      rw [hsplit, sum_insert hnm, Nat.sub_self, pow_zero]
      have hdouble : ∑ k ∈ Icc 2 L, 2 ^ (L + 1 - k) = 2 * ∑ k ∈ Icc 2 L, 2 ^ (L - k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hkL : k ≤ L := (mem_Icc.mp hk).2
        have : L + 1 - k = (L - k) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      rw [hdouble]
      have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
      have hev : 2 ^ L % 2 = 0 := by
        have : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
        omega
      omega

private lemma two_mul_sum_div_pow_two_le (M L : ℕ) :
    2 * (∑ k ∈ Icc 2 L, M / 2 ^ k) ≤ M := by
  by_cases hL2 : L < 2
  · have hempty : Icc 2 L = ∅ := by ext x; simp; omega
    rw [hempty, sum_empty]; omega
  have hmul : 2 ^ L * (∑ k ∈ Icc 2 L, M / 2 ^ k) ≤ (2 ^ L / 2) * M := by
    rw [mul_sum]
    have hpt : ∀ k ∈ Icc 2 L, 2 ^ L * (M / 2 ^ k) ≤ 2 ^ (L - k) * M := by
      intro k hk
      have hkL : k ≤ L := (mem_Icc.mp hk).2
      have hpow : 2 ^ L = 2 ^ (L - k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkL]
      rw [hpow, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le M (2 ^ k))
    calc
      ∑ k ∈ Icc 2 L, 2 ^ L * (M / 2 ^ k) ≤ ∑ k ∈ Icc 2 L, 2 ^ (L - k) * M :=
        sum_le_sum hpt
      _ = (∑ k ∈ Icc 2 L, 2 ^ (L - k)) * M := (sum_mul _ _ _).symm
      _ ≤ (2 ^ L / 2) * M := by
        have := sum_pow_two_sub_le L (by omega)
        exact Nat.mul_le_mul_right M (by omega)
  cases L with
  | zero => omega
  | succ L' =>
    have hpow : 2 ^ (L' + 1) = 2 * 2 ^ L' := by ring
    have hdiv : 2 ^ (L' + 1) / 2 = 2 ^ L' := by omega
    rw [hdiv] at hmul
    have hpos : 0 < 2 ^ L' := by positivity
    nlinarith

private lemma excess_ge (M : ℕ) (hM : 8 ≤ M) :
    (Nat.log 2 M - 3) * M + Nat.log 2 M + 2 ≤ excess M := by
  set L := Nat.log 2 M
  have hL3 : 3 ≤ L := Nat.le_log_of_pow_le (by decide) hM
  have hL2 : 2 ≤ L := by omega
  have h2L_le : 2 ^ L ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hM_lt : M < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hdecomp : ∀ k ∈ Icc 2 L,
      (2 ^ k - 2) * (M / 2 ^ k) + (M % 2 ^ k) + 2 * (M / 2 ^ k) = M := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hge2 : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdm : 2 ^ k * (M / 2 ^ k) + M % 2 ^ k = M := Nat.div_add_mod M (2 ^ k)
    have hsub : (2 ^ k - 2) * (M / 2 ^ k) + 2 * (M / 2 ^ k) = 2 ^ k * (M / 2 ^ k) := by
      rw [← add_mul, Nat.sub_add_cancel hge2]
    omega
  have hsum_eq : excess M + (∑ k ∈ Icc 2 L, M % 2 ^ k) + 2 * (∑ k ∈ Icc 2 L, M / 2 ^ k) =
      (L - 1) * M := by
    unfold excess
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    rw [sum_congr rfl hdecomp, sum_const, Nat.card_Icc, smul_eq_mul]
    congr 1 <;> omega
  have hge : L + 2 ≤ 2 ^ L := add_two_le_pow_two L hL2
  have hrem_le : ∑ k ∈ Icc 2 L, M % 2 ^ k ≤ M - L - 2 := by
    have hsplit : Icc 2 L = insert L (Icc 2 (L - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnm : L ∉ Icc 2 (L - 1) := by simp; omega
    rw [hsplit, sum_insert hnm]
    have hmodL : M % 2 ^ L = M - 2 ^ L := by
      have hdivL : M / 2 ^ L = 1 := by
        have h1 : 1 ≤ M / 2 ^ L := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have hpowL : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
        have h2 : M / 2 ^ L < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
        omega
      have hdm := Nat.div_add_mod M (2 ^ L)
      rw [hdivL, mul_one] at hdm
      omega
    have hrest : ∑ k ∈ Icc 2 (L - 1), M % 2 ^ k ≤ 2 ^ L - L - 2 := by
      calc
        ∑ k ∈ Icc 2 (L - 1), M % 2 ^ k ≤ ∑ k ∈ Icc 2 (L - 1), (2 ^ k - 1) := by
          refine sum_le_sum fun k _ => ?_
          have := Nat.mod_lt M (by positivity : 0 < 2 ^ k)
          omega
        _ = 2 ^ L - L - 2 := sum_pow_two_sub_one L hL2
    omega
  have hdiv_le := two_mul_sum_div_pow_two_le M L
  have hsubM : (L - 3) * M + 2 * M = (L - 1) * M := by
    rw [← add_mul, show L - 3 + 2 = L - 1 by omega]
  have hLM : L + 2 ≤ M := le_trans hge h2L_le
  omega

private lemma h1_of_s2_bound {n : ℕ} (hn : 1 ≤ n)
    (hbound :
      let N := c n
      let M := N - 3
      let Q := (Icc 4 N).filter Nat.Prime
      2 * ((∑ q ∈ Q, (pop2 (3 + q) - 1)) + ∑ j ∈ Ico n M, pop2 j) ≤ excess M) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  dsimp only at hbound
  set N := c n
  set M := N - 3
  have hN4 : 4 ≤ N := c_ge_four n
  have hM1 : 1 ≤ M := by omega
  have hN_eq : M + 3 = N := by omega
  set I := Icc 4 N
  set S := I.filter (fun m => ¬ m.Prime)
  set Q := I.filter Nat.Prime
  set P := Q.card
  have hI_eq : I = S ∪ Q := by
    ext x; simp only [I, S, Q, mem_union, mem_filter]
    by_cases hx : x.Prime <;> tauto
  have hdisj : Disjoint S Q := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hS_card : S.card = n := composites_card n hn
  have hI_card : I.card = M := by rw [Nat.card_Icc]; omega
  have hnP : n + P = M := by
    have := card_union_of_disjoint hdisj
    rw [← hI_eq, hI_card, hS_card] at this
    exact this.symm
  have hQ_odd : ∀ q ∈ Q, q % 2 = 1 := by
    intro q hq
    have hq4 : 4 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hqp : q.Prime := (mem_filter.mp hq).2
    have hne2 : q ≠ 2 := by omega
    have := hqp.eq_two_or_odd
    omega
  have hIE := pairSym_union_eq hdisj
  rw [← hI_eq] at hIE
  have hQ_lb : P * (P - 1) ≤ pairSym Q := pairSym_Q_ge hQ_odd
  have hT2_ub : (∑ q ∈ Q, ∑ a ∈ I.erase q, (a + q).factorization 2) ≤
      P * (M - 1) + ∑ q ∈ Q, (pop2 (3 + q) - 1) := by
    have hpt : ∀ q ∈ Q,
        (∑ a ∈ I.erase q, (a + q).factorization 2) ≤ (M - 1) + (pop2 (3 + q) - 1) := by
      intro q hq
      have hq4 : 4 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
      have hqN : q ≤ N := (mem_Icc.mp (mem_filter.mp hq).1).2
      have h1 := sum_erase_add_v2_le hq4 hqN (hQ_odd q hq)
      have h2 : 1 ≤ pop2 (3 + q) := pop2_pos (by omega)
      change (∑ a ∈ (Icc 4 N).erase q, (a + q).factorization 2) ≤ (N - 3 - 1) + (pop2 (3 + q) - 1)
      omega
    calc
      ∑ q ∈ Q, ∑ a ∈ I.erase q, (a + q).factorization 2
          ≤ ∑ q ∈ Q, ((M - 1) + (pop2 (3 + q) - 1)) := sum_le_sum hpt
      _ = P * (M - 1) + ∑ q ∈ Q, (pop2 (3 + q) - 1) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hsf_split := sf_v2_split hn (by omega : n ≤ M)
  have hleg_sum : (∑ j ∈ Ico n M, (Nat.factorial j).factorization 2) +
      (∑ j ∈ Ico n M, pop2 j) = ∑ j ∈ Ico n M, j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun j _ => v2_factorial_add_pop2 j)
  have hsum_j : 2 * (∑ j ∈ Ico n M, j) = 2 * P * n + P * (P - 1) := by
    rw [← hnP]
    exact two_mul_sum_Ico n P
  have hPM : 2 * P * n + 2 * (P * (P - 1)) = 2 * (P * (M - 1)) := by
    cases hP : P with
    | zero => simp
    | succ P' =>
      rw [hP] at hnP
      have h1 : P' + 1 - 1 = P' := by omega
      have h2 : M - 1 = n + P' := by omega
      rw [h1, h2]
      ring
  have hI_ex : 2 * (sf (M - 1)).factorization 2 + excess M ≤ pairSym I := by
    have := pairSym_Icc_ge M hM1
    rwa [hN_eq] at this
  have hv_eq : 2 * (v n).factorization 2 = pairSym S := by
    rw [v_factorization_two n hn, pairSym_eq_two_mul_pairV2]
  omega

private lemma h1_of_P_bound {n : ℕ} (hn : 1 ≤ n) (hM4 : 4 ≤ c n - 3)
    (hbound :
      let M := c n - 3
      let L := Nat.log 2 M
      let P := ((Icc 4 (c n)).filter Nat.Prime).card
      2 * P * (2 * L + 1) ≤ excess M) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  dsimp only at hbound
  set N := c n
  set M := N - 3
  set L := Nat.log 2 M
  set Q := (Icc 4 N).filter Nat.Prime
  set P := Q.card
  have hL2 : 2 ≤ L := Nat.le_log_of_pow_le (by decide) hM4
  have hM_lt : M < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have h2L1_ge : 8 ≤ 2 ^ (L + 1) := by
    have : 2 ^ 3 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply h1_of_s2_bound hn
  dsimp only
  have hsQ : ∑ q ∈ Q, (pop2 (3 + q) - 1) ≤ P * L := by
    calc
      ∑ q ∈ Q, (pop2 (3 + q) - 1) ≤ ∑ _q ∈ Q, L := by
        refine sum_le_sum fun q hq => ?_
        have hq4 : 4 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
        have hqN : q ≤ N := (mem_Icc.mp (mem_filter.mp hq).1).2
        have hqp : q.Prime := (mem_filter.mp hq).2
        have hq_odd : q % 2 = 1 := by
          have := hqp.eq_two_or_odd; omega
        have hev : (3 + q) % 2 = 0 := by omega
        have hlt : 3 + q < 2 ^ (L + 2) := by
          have : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by ring
          omega
        have := pop2_even_le_of_lt_pow hev hlt
        omega
      _ = P * L := by rw [sum_const, smul_eq_mul]
  have hsIco : ∑ j ∈ Ico n M, pop2 j ≤ P * (L + 1) := by
    have hI_eq : Icc 4 N = (Icc 4 N).filter (fun m => ¬ m.Prime) ∪ Q := by
      ext x; simp only [Q, mem_union, mem_filter]; by_cases hx : x.Prime <;> tauto
    have hdisj : Disjoint ((Icc 4 N).filter (fun m => ¬ m.Prime)) Q := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hS_card : ((Icc 4 N).filter (fun m => ¬ m.Prime)).card = n := composites_card n hn
    have hI_card : (Icc 4 N).card = M := by rw [Nat.card_Icc]; omega
    have hnP : n + P = M := by
      have := card_union_of_disjoint hdisj
      rw [← hI_eq, hI_card, hS_card] at this
      exact this.symm
    calc
      ∑ j ∈ Ico n M, pop2 j ≤ ∑ _j ∈ Ico n M, (L + 1) := by
        refine sum_le_sum fun j hj => ?_
        exact pop2_le_of_lt_pow (lt_trans (mem_Ico.mp hj).2 hM_lt)
      _ = (M - n) * (L + 1) := by rw [sum_const, Nat.card_Ico, smul_eq_mul]
      _ = P * (L + 1) := by congr 1 <;> omega
  nlinarith

/-! ## Section 5: 10-prime candidate filter, block-30 counter, and Regions 1-3 -/

private def cand10 (m : ℕ) : Bool :=
  4 ≤ m &&
    (m == 5 || m == 7 || m == 11 || m == 13 || m == 17 || m == 19 || m == 23 || m == 29 ||
      (m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0 && m % 11 != 0 &&
       m % 13 != 0 && m % 17 != 0 && m % 19 != 0 && m % 23 != 0 && m % 29 != 0))

private lemma not_dvd_of_prime_ne {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hne : p ≠ d) :
    p % d ≠ 0 := by
  intro h0
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
  · omega
  · exact hne h2.symm

private lemma cand10_of_prime {p : ℕ} (hp : p.Prime) (h4 : 4 ≤ p) : cand10 p = true := by
  unfold cand10
  by_cases hsmall : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29
  · rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have h5 : p ≠ 5 := fun h => hsmall (Or.inl h)
    have h7 : p ≠ 7 := fun h => hsmall (Or.inr (Or.inl h))
    have h11 : p ≠ 11 := fun h => hsmall (Or.inr (Or.inr (Or.inl h)))
    have h13 : p ≠ 13 := fun h => hsmall (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have h17 : p ≠ 17 := fun h => hsmall (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have h19 : p ≠ 19 := fun h => hsmall (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have h23 : p ≠ 23 := fun h => hsmall (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have h29 : p ≠ 29 := fun h => hsmall (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    have h2 : p % 2 ≠ 0 := not_dvd_of_prime_ne hp (by decide) (by omega)
    have h3 : p % 3 ≠ 0 := not_dvd_of_prime_ne hp (by decide) (by omega)
    have h5' : p % 5 ≠ 0 := not_dvd_of_prime_ne hp (by decide) h5
    have h7' : p % 7 ≠ 0 := not_dvd_of_prime_ne hp (by decide) h7
    have h11' : p % 11 ≠ 0 := not_dvd_of_prime_ne hp (by decide) h11
    have h13' : p % 13 ≠ 0 := not_dvd_of_prime_ne hp (by decide) h13
    have h17' : p % 17 ≠ 0 := not_dvd_of_prime_ne hp (by decide) h17
    have h19' : p % 19 ≠ 0 := not_dvd_of_prime_ne hp (by decide) h19
    have h23' : p % 23 ≠ 0 := not_dvd_of_prime_ne hp (by decide) h23
    have h29' : p % 29 ≠ 0 := not_dvd_of_prime_ne hp (by decide) h29
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
    exact ⟨h4, Or.inr ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5'⟩, h7'⟩, h11'⟩, h13'⟩, h17'⟩, h19'⟩, h23'⟩, h29'⟩⟩

private def wheel30Residues : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29]

private def cand7 (m : ℕ) : Bool :=
  m % 7 != 0 && m % 11 != 0 && m % 13 != 0 && m % 17 != 0 &&
    m % 19 != 0 && m % 23 != 0 && m % 29 != 0

private def block30 (k : ℕ) : ℕ :=
  if k = 0 then 8
  else (wheel30Residues.filter (fun r => cand7 (30 * k + r))).length

private lemma wheel30_mem {r : ℕ} (hr : r < 30)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) : r ∈ wheel30Residues := by
  unfold wheel30Residues
  interval_cases r <;> simp_all

private lemma list_toFinset_card_le : ∀ (l : List ℕ), l.toFinset.card ≤ l.length
  | [] => by simp
  | a :: t => by
    rw [List.toFinset_cons, List.length_cons]
    have ih := list_toFinset_card_le t
    by_cases ha : a ∈ t.toFinset
    · rw [insert_eq_of_mem ha]; omega
    · rw [card_insert_of_notMem ha]; omega

private lemma list_toFinset_card_eq_of_nodup : ∀ {l : List ℕ}, l.Nodup → l.toFinset.card = l.length
  | [], _ => by simp
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, List.length_cons,
        card_insert_of_notMem (by simpa using hnd.1), list_toFinset_card_eq_of_nodup hnd.2]

private lemma sum_le_sum_subset_nat {A B : Finset ℕ} (hAB : A ⊆ B) (f : ℕ → ℕ) :
    ∑ x ∈ A, f x ≤ ∑ x ∈ B, f x := by
  have hU : A ∪ (B \ A) = B := union_sdiff_of_subset hAB
  have hD : Disjoint A (B \ A) := disjoint_sdiff
  have hsum : (∑ x ∈ A, f x) + (∑ x ∈ B \ A, f x) = ∑ x ∈ B, f x := by
    rw [← sum_union hD, hU]
  omega

private lemma card_block30_le {k : ℕ} (hk : 1 ≤ k) :
    ((Ico (30 * k) (30 * (k + 1))).filter (fun m => cand10 m = true)).card ≤ block30 k := by
  have hkne : k ≠ 0 := by omega
  unfold block30
  rw [if_neg hkne]
  set L := wheel30Residues.filter (fun r => cand7 (30 * k + r))
  have hsub : (Ico (30 * k) (30 * (k + 1))).filter (fun m => cand10 m = true) ⊆
      L.toFinset.image (fun r => 30 * k + r) := by
    intro m hm
    obtain ⟨hI, hc⟩ := mem_filter.mp hm
    have hlo : 30 * k ≤ m := (mem_Ico.mp hI).1
    have hhi : m < 30 * (k + 1) := (mem_Ico.mp hI).2
    have hm30 : 30 ≤ m := by omega
    unfold cand10 at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
    rcases hc.2 with hsmall | ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩
    · rcases hsmall with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> omega
    · set r := m - 30 * k
      have hr30 : r < 30 := by omega
      have hmr : 30 * k + r = m := by omega
      have hr2 : r % 2 ≠ 0 := by omega
      have hr3 : r % 3 ≠ 0 := by omega
      have hr5 : r % 5 ≠ 0 := by omega
      have hrmem : r ∈ wheel30Residues := wheel30_mem hr30 hr2 hr3 hr5
      have hc7 : cand7 (30 * k + r) = true := by
        rw [hmr]
        unfold cand7
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨⟨⟨⟨⟨⟨h7, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩
      exact mem_image.mpr ⟨r, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hrmem, hc7⟩), hmr⟩
  calc
    ((Ico (30 * k) (30 * (k + 1))).filter (fun m => cand10 m = true)).card
        ≤ (L.toFinset.image (fun r => 30 * k + r)).card := card_le_card hsub
    _ ≤ L.toFinset.card := card_image_le
    _ ≤ L.length := list_toFinset_card_le L

private def sumBlock30Aux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, k, acc => sumBlock30Aux n (k + 1) (acc + block30 k)

private lemma sumBlock30Aux_eq (n k acc : ℕ) :
    sumBlock30Aux n k acc = acc + ∑ i ∈ range n, block30 (k + i) := by
  induction n generalizing k acc with
  | zero => simp [sumBlock30Aux]
  | succ n ih =>
    rw [sumBlock30Aux, ih, sum_range_succ']
    have hshift : ∑ i ∈ range n, block30 (k + 1 + i) = ∑ i ∈ range n, block30 (k + (i + 1)) :=
      sum_congr rfl fun i _ => by congr 1 <;> omega
    rw [hshift, add_zero]
    omega

private lemma card_cand10_le_sum_block30 (K : ℕ) :
    ((Icc 4 (30 * K - 1)).filter (fun m => cand10 m = true)).card ≤
      ∑ k ∈ range K, block30 k := by
  induction K with
  | zero =>
    have hempty : Icc 4 (30 * 0 - 1) = ∅ := by ext x; simp
    rw [hempty]; simp
  | succ K ih =>
    by_cases hK : K = 0
    · subst hK
      have hbase : ((Icc 4 29).filter (fun m => cand10 m = true)).card = 8 := by decide
      simpa [block30] using hbase.le
    · have hK1 : 1 ≤ K := by omega
      have hU : Icc 4 (30 * (K + 1) - 1) = Icc 4 (30 * K - 1) ∪ Ico (30 * K) (30 * (K + 1)) := by
        ext x; simp only [mem_Icc, mem_union, mem_Ico]; omega
      have hD : Disjoint (Icc 4 (30 * K - 1)) (Ico (30 * K) (30 * (K + 1))) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (mem_Icc.mp h1).2; have := (mem_Ico.mp h2).1; omega
      rw [hU, filter_union, card_union_of_disjoint (hD.mono (filter_subset _ _) (filter_subset _ _)),
          sum_range_succ]
      exact Nat.add_le_add ih (card_block30_le hK1)

private lemma card_prime_Icc_le_sumBlock30 {N K : ℕ} (hNK : N ≤ 30 * K - 1) :
    ((Icc 4 N).filter Nat.Prime).card ≤ sumBlock30Aux K 0 0 := by
  rw [sumBlock30Aux_eq, zero_add]
  have hsub : (Icc 4 N).filter Nat.Prime ⊆ (Icc 4 (30 * K - 1)).filter (fun m => cand10 m = true) := by
    intro p hp
    obtain ⟨hI, hpr⟩ := mem_filter.mp hp
    have h4 : 4 ≤ p := (mem_Icc.mp hI).1
    have hle : p ≤ N := (mem_Icc.mp hI).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h4, by omega⟩, cand10_of_prime hpr h4⟩
  have h0 : ∑ i ∈ range K, block30 (0 + i) = ∑ k ∈ range K, block30 k := by
    refine sum_congr rfl fun i _ => by simp
  rw [h0]
  exact (card_le_card hsub).trans (card_cand10_le_sum_block30 K)

/-! ### Region 1: Direct exact verification for 4 <= c(n) <= 66 (1 <= n <= 47) -/

private def compBool (m : ℕ) : Bool :=
  4 ≤ m && (m % 2 == 0 || m % 3 == 0 || m % 5 == 0 || m % 7 == 0) && m != 5 && m != 7

private lemma compBool_iff {m : ℕ} (hm : m ≤ 66) :
    compBool m = true ↔ 1 < m ∧ ¬ m.Prime := by
  unfold compBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨h4, hdiv⟩, h5⟩, h7⟩
    refine ⟨by omega, fun hp => ?_⟩
    rcases hdiv with ((h2 | h3) | h5d) | h7d
    · exact not_dvd_of_prime_ne hp (by decide) (by omega) h2
    · exact not_dvd_of_prime_ne hp (by decide) (by omega) h3
    · exact not_dvd_of_prime_ne hp (by decide) h5 h5d
    · exact not_dvd_of_prime_ne hp (by decide) h7 h7d
  · rintro ⟨h1, hnp⟩
    have hne2 : m ≠ 2 := fun h => hnp (h ▸ Nat.prime_two)
    have hne3 : m ≠ 3 := fun h => hnp (h ▸ Nat.prime_three)
    have hne5 : m ≠ 5 := fun h => hnp (h ▸ (by decide : Nat.Prime 5))
    have hne7 : m ≠ 7 := fun h => hnp (h ▸ (by decide : Nat.Prime 7))
    have h4 : 4 ≤ m := by omega
    refine ⟨⟨⟨h4, ?_⟩, hne5⟩, hne7⟩
    set d := m.minFac
    have hdp : d.Prime := Nat.minFac_prime (by omega)
    have hdvd : d ∣ m := Nat.minFac_dvd m
    have hsq : d ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hd8 : d ≤ 8 := by nlinarith
    have hdcases : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
      have hd2 : 2 ≤ d := hdp.two_le
      interval_cases d
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hdp (by decide)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hdp (by decide)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hdp (by decide)
    rcases hdcases with h | h | h | h
    · left; left; left; rw [h] at hdvd; exact Nat.mod_eq_zero_of_dvd hdvd
    · left; left; right; rw [h] at hdvd; exact Nat.mod_eq_zero_of_dvd hdvd
    · left; right; rw [h] at hdvd; exact Nat.mod_eq_zero_of_dvd hdvd
    · right; rw [h] at hdvd; exact Nat.mod_eq_zero_of_dvd hdvd

private def v2Nat : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 == 0 then 1 + v2Nat ((n + 1) / 2) else 0

private lemma v2Nat_eq_factorization (n : ℕ) : v2Nat n = n.factorization 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [v2Nat]
    | succ m =>
      unfold v2Nat
      by_cases he : (m + 1) % 2 = 0
      · have hbeq : ((m + 1) % 2 == 0) = true := by simp [he]
        rw [if_pos hbeq]
        set k := (m + 1) / 2
        have hmul : m + 1 = 2 * k := by omega
        have hkpos : 0 < k := by omega
        rw [ih k (by omega)]
        conv_rhs => rw [hmul]
        rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by omega : k ≠ 0),
            Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
      · have hbeq : ((m + 1) % 2 == 0) = false := by simp [he]
        rw [if_neg (by simp [hbeq])]
        exact (Nat.factorization_eq_zero_of_not_dvd (by omega)).symm

private def pairWithList (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: t => v2Nat (a + b) + pairWithList b t

private lemma pairWithList_eq {b : ℕ} : ∀ (l : List ℕ), l.Nodup →
    pairWithList b l = ∑ a ∈ l.toFinset, (a + b).factorization 2
  | [], _ => by simp [pairWithList]
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [pairWithList, v2Nat_eq_factorization, pairWithList_eq t hnd.2, List.toFinset_cons,
        sum_insert (by simpa using hnd.1)]

private def checkSmallAux : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | steps + 1, cur, comps, ncnt, sfv, pv =>
    if compBool cur then
      let ncnt' := ncnt + 1
      let sfv' := sfv + (ncnt - pop2 ncnt)
      let pv' := pv + pairWithList cur comps
      (sfv' <= pv') && checkSmallAux steps (cur + 1) (cur :: comps) ncnt' sfv' pv'
    else
      checkSmallAux steps (cur + 1) comps ncnt sfv pv

private lemma checkSmallAux_ok : checkSmallAux 63 4 [] 0 0 0 = true := by
  decide +kernel

private lemma checkSmallAux_inv :
    ∀ (steps cur : ℕ) (comps : List ℕ) (ncnt sfv pv : ℕ),
      4 ≤ cur → cur + steps ≤ 67 →
      comps.Nodup →
      comps.toFinset = (Ico 4 cur).filter (fun m => compBool m = true) →
      ncnt = comps.length →
      sfv = (if ncnt = 0 then 0 else (sf (ncnt - 1)).factorization 2) →
      pv = pairV2 comps.toFinset →
      checkSmallAux steps cur comps ncnt sfv pv = true →
      ∀ N, cur ≤ N → N < cur + steps → compBool N = true →
        let S := (Icc 4 N).filter (fun m => compBool m = true)
        (sf (S.card - 1)).factorization 2 ≤ pairV2 S
  | 0, cur, comps, ncnt, sfv, pv, _, _, _, _, _, _, _, _, N, h1, h2, _ => by omega
  | steps + 1, cur, comps, ncnt, sfv, pv, hcur4, hhi, hnd, hset, hlen, hsfv, hpv, hchk, N, hN1, hN2, hNc => by
    unfold checkSmallAux at hchk
    by_cases hc : compBool cur = true
    · rw [if_pos hc] at hchk
      dsimp only at hchk
      rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hcur_notmem : cur ∉ comps := by
        intro hm
        have := List.mem_toFinset.mpr hm
        rw [hset] at this
        have := (mem_Ico.mp (mem_filter.mp this).1).2
        omega
      have hnd' : (cur :: comps).Nodup := List.nodup_cons.mpr ⟨hcur_notmem, hnd⟩
      have hset' : (cur :: comps).toFinset = (Ico 4 (cur + 1)).filter (fun m => compBool m = true) := by
        rw [List.toFinset_cons, hset]
        ext x; simp only [mem_insert, mem_filter, mem_Ico]
        constructor
        · rintro (rfl | ⟨⟨h1, h2⟩, hx⟩)
          · exact ⟨⟨hcur4, by omega⟩, hc⟩
          · exact ⟨⟨h1, by omega⟩, hx⟩
        · rintro ⟨⟨h1, h2⟩, hx⟩
          by_cases hxc : x = cur
          · left; exact hxc
          · right; exact ⟨⟨h1, by omega⟩, hx⟩
      have hsfv' : sfv + (ncnt - pop2 ncnt) = (sf ncnt).factorization 2 := by
        have hleg := v2_factorial_add_pop2 ncnt
        cases ncnt with
        | zero =>
          simp only [if_true] at hsfv
          subst hsfv
          simp [sf, pop2]
        | succ k =>
          simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hsfv
          rw [hsfv]
          have hsf_step : sf (k + 1) = sf k * Nat.factorial (k + 1) := by
            unfold sf; exact prod_range_succ _ (k + 1)
          have hsf_nz : sf k ≠ 0 := by
            unfold sf; exact prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero j
          rw [hsf_step,
              Nat.factorization_mul hsf_nz (Nat.factorial_ne_zero (k + 1)),
              Finsupp.add_apply]
          omega
      have hpv' : pv + pairWithList cur comps = pairV2 (cur :: comps).toFinset := by
        rw [hpv, pairWithList_eq comps hnd]
        unfold pairV2
        rw [List.toFinset_cons, sum_insert (by simpa using hcur_notmem)]
        have hcur_filt : (insert cur comps.toFinset).filter (fun a => a < cur) = comps.toFinset := by
          ext a
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | ha, hlt⟩
            · omega
            · exact ha
          · intro ha
            have ha' : a ∈ Ico 4 cur := (mem_filter.mp (hset ▸ ha)).1
            exact ⟨Or.inr ha, (mem_Ico.mp ha').2⟩
        have hother : ∀ b ∈ comps.toFinset,
            (insert cur comps.toFinset).filter (fun a => a < b) =
              comps.toFinset.filter (fun a => a < b) := by
          intro b hb
          have hb_lt : b < cur := (mem_Ico.mp (mem_filter.mp (hset ▸ hb)).1).2
          ext a
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | ha, hlt⟩
            · omega
            · exact ⟨ha, hlt⟩
          · rintro ⟨ha, hlt⟩; exact ⟨Or.inr ha, hlt⟩
        have hsum_eq :
            (∑ b ∈ comps.toFinset, ∑ a ∈ (insert cur comps.toFinset).filter (fun a => a < b),
              (a + b).factorization 2) =
            ∑ b ∈ comps.toFinset, ∑ a ∈ comps.toFinset.filter (fun a => a < b),
              (a + b).factorization 2 :=
          sum_congr rfl fun b hb => by rw [hother b hb]
        rw [hcur_filt, hsum_eq, add_comm]
      by_cases hNeq : N = cur
      · rw [hNeq]
        dsimp only
        have hIcc_eq : (Icc 4 cur).filter (fun m => compBool m = true) = (cur :: comps).toFinset := by
          rw [hset']
          ext x
          simp only [mem_filter, mem_Icc, mem_Ico]
          constructor <;> rintro ⟨⟨h1, h2⟩, hx⟩ <;> exact ⟨⟨h1, by omega⟩, hx⟩
        rw [hIcc_eq, list_toFinset_card_eq_of_nodup hnd', List.length_cons, ← hlen,
            Nat.add_sub_cancel, ← hsfv', ← hpv']
        exact hchk.1
      · exact checkSmallAux_inv steps (cur + 1) (cur :: comps) (ncnt + 1)
          (sfv + (ncnt - pop2 ncnt)) (pv + pairWithList cur comps)
          (by omega) (by omega) hnd' hset' (by simp [hlen])
          (by simp [hsfv']) hpv' hchk.2 N (by omega) (by omega) hNc
    · have hcf : compBool cur = false := Bool.eq_false_iff.mpr hc
      rw [if_neg (by simp [hcf])] at hchk
      have hNeq : N ≠ cur := fun h => hc (h ▸ hNc)
      have hset' : comps.toFinset = (Ico 4 (cur + 1)).filter (fun m => compBool m = true) := by
        rw [hset]
        ext x; simp only [mem_filter, mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, hx⟩; exact ⟨⟨h1, by omega⟩, hx⟩
        · rintro ⟨⟨h1, h2⟩, hx⟩
          have hxc : x ≠ cur := fun h => hc (h ▸ hx)
          exact ⟨⟨h1, by omega⟩, hx⟩
      exact checkSmallAux_inv steps (cur + 1) comps ncnt sfv pv
        (by omega) (by omega) hnd hset' hlen hsfv hpv hchk N (by omega) (by omega) hNc

private lemma region1 {n : ℕ} (hn : 1 ≤ n) (hN : c n ≤ 66) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  have h4 : 4 ≤ c n := c_ge_four n
  have hmem := Nat.nth_mem_of_infinite infinite_composites (n - 1)
  change 1 < c n ∧ ¬ (c n).Prime at hmem
  have hcb : compBool (c n) = true := (compBool_iff hN).mpr hmem
  have hinv := checkSmallAux_inv 63 4 [] 0 0 0 (by decide) (by decide)
    List.nodup_nil (by ext x; simp) rfl rfl (by simp [pairV2]) checkSmallAux_ok
    (c n) h4 (by omega) hcb
  dsimp only at hinv
  have hSeq : (Icc 4 (c n)).filter (fun m => compBool m = true) =
      (Icc 4 (c n)).filter (fun m => ¬ m.Prime) := by
    ext m
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hm4, hmN⟩, hc⟩
      exact ⟨⟨hm4, hmN⟩, ((compBool_iff (by omega)).mp hc).2⟩
    · rintro ⟨⟨hm4, hmN⟩, hnp⟩
      exact ⟨⟨hm4, hmN⟩, (compBool_iff (by omega)).mpr ⟨by omega, hnp⟩⟩
  rw [hSeq, composites_card n hn] at hinv
  rwa [v_factorization_two n hn]

/-! ### Region 2: Fast 1D prefix-sum check for 64 <= M < 1024 (67 <= c(n) <= 1026) -/

private def excessNatAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, M, p2, acc =>
    if p2 <= M then excessNatAux steps M (2 * p2) (acc + (p2 - 2) * (M / p2))
    else acc

private def excessNat (M : ℕ) : ℕ :=
  excessNatAux 16 M 4 0

private lemma excessNatAux_eq :
    ∀ (steps k M acc : ℕ), 1 ≤ k → Nat.log 2 M < k + steps →
      excessNatAux steps M (2 ^ k) acc =
        acc + ∑ j ∈ Icc k (Nat.log 2 M), (2 ^ j - 2) * (M / 2 ^ j)
  | 0, k, M, acc, _, hlt => by
    have hempty : Icc k (Nat.log 2 M) = ∅ := by ext x; simp; omega
    rw [excessNatAux, hempty, sum_empty, add_zero]
  | steps + 1, k, M, acc, hk1, hlt => by
    unfold excessNatAux
    by_cases hle : 2 ^ k ≤ M
    · rw [if_pos hle]
      have hkL : k ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by decide) hle
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
      rw [hpow, excessNatAux_eq steps (k + 1) M _ (by omega) (by omega)]
      have hIcc : Icc k (Nat.log 2 M) = insert k (Icc (k + 1) (Nat.log 2 M)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnm : k ∉ Icc (k + 1) (Nat.log 2 M) := by simp
      rw [hIcc, sum_insert hnm]
      omega
    · rw [if_neg hle]
      have hkgt : Nat.log 2 M < k := by
        by_contra h
        have h1 : k ≤ Nat.log 2 M := by omega
        have hM0 : M ≠ 0 := by
          intro h0; subst h0; simp at h1; omega
        have := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1).trans (Nat.pow_log_le_self 2 hM0)
        exact hle this
      have hempty : Icc k (Nat.log 2 M) = ∅ := by ext x; simp; omega
      rw [hempty, sum_empty, add_zero]

private lemma excessNat_eq {M : ℕ} (hM : M < 2 ^ 18) : excessNat M = excess M := by
  unfold excessNat excess
  have hlog : Nat.log 2 M < 2 + 16 := by
    by_cases h0 : M = 0
    · subst h0; simp
    · exact Nat.log_lt_of_lt_pow h0 hM
  simpa using excessNatAux_eq 16 2 M 0 (by decide) hlog

private def checkMid1024Aux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | steps + 1, M, ccnt, cs2, lo, win =>
    let N := M + 4
    let isC := cand10 N
    let ccnt' := if isC then ccnt + 1 else ccnt
    let cs2' := if isC then cs2 + (pop2 (3 + N) - 1) else cs2
    let lo' := if isC then lo else lo + 1
    let win' := if isC then win + pop2 M else win + pop2 M - pop2 lo
    let M' := M + 1
    let ok := if 64 <= M' then 2 * (cs2' + win') <= excessNat M' else true
    ok && checkMid1024Aux steps M' ccnt' cs2' lo' win'

private lemma checkMid1024_ok : checkMid1024Aux 1023 0 0 0 0 0 = true := by
  decide +kernel

private lemma checkMid1024Aux_inv :
    ∀ (steps M ccnt cs2 lo win : ℕ),
      M + steps ≤ 1023 →
      ccnt = ((Ico 4 (M + 4)).filter (fun m => cand10 m = true)).card →
      cs2 = ∑ q ∈ (Ico 4 (M + 4)).filter (fun m => cand10 m = true), (pop2 (3 + q) - 1) →
      lo + ccnt = M →
      win = ∑ j ∈ Ico lo M, pop2 j →
      checkMid1024Aux steps M ccnt cs2 lo win = true →
      ∀ M0, M + 1 ≤ M0 → M0 ≤ M + steps → 64 ≤ M0 →
        let C := (Icc 4 (M0 + 3)).filter (fun m => cand10 m = true)
        2 * ((∑ q ∈ C, (pop2 (3 + q) - 1)) + ∑ j ∈ Ico (M0 - C.card) M0, pop2 j) ≤ excess M0
  | 0, M, _, _, _, _, _, _, _, _, _, _, M0, h1, h2, _ => by omega
  | steps + 1, M, ccnt, cs2, lo, win, hhi, hcc, hcs, hlo, hwin, hchk, M0, hM1, hM2, h64 => by
    unfold checkMid1024Aux at hchk
    dsimp only at hchk
    rw [Bool.and_eq_true] at hchk
    set N := M + 4
    have hIcc_eq : Icc 4 N = insert N (Ico 4 N) := by
      ext x; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    have hIco_eq : Ico 4 (N + 1) = insert N (Ico 4 N) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have hNnm : N ∉ Ico 4 N := by simp
    have hcc' : (if cand10 N = true then ccnt + 1 else ccnt) =
        ((Ico 4 (N + 1)).filter (fun m => cand10 m = true)).card := by
      rw [hIco_eq, filter_insert, hcc]
      by_cases hc : cand10 N = true
      · rw [if_pos hc, if_pos hc, card_insert_of_notMem (fun h => hNnm (mem_filter.mp h).1)]
      · rw [if_neg hc, if_neg hc]
    have hcs' : (if cand10 N = true then cs2 + (pop2 (3 + N) - 1) else cs2) =
        ∑ q ∈ (Ico 4 (N + 1)).filter (fun m => cand10 m = true), (pop2 (3 + q) - 1) := by
      rw [hIco_eq, filter_insert, hcs]
      by_cases hc : cand10 N = true
      · rw [if_pos hc, if_pos hc, sum_insert (fun h => hNnm (mem_filter.mp h).1), add_comm]
      · rw [if_neg hc, if_neg hc]
    have hlo' : (if cand10 N = true then lo else lo + 1) +
        (if cand10 N = true then ccnt + 1 else ccnt) = M + 1 := by
      by_cases hc : cand10 N = true <;> simp [hc] <;> omega
    have hwin' : (if cand10 N = true then win + pop2 M else win + pop2 M - pop2 lo) =
        ∑ j ∈ Ico (if cand10 N = true then lo else lo + 1) (M + 1), pop2 j := by
      have hgrow : ∑ j ∈ Ico lo (M + 1), pop2 j = win + pop2 M := by
        have hU : Ico lo (M + 1) = insert M (Ico lo M) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        have hnm : M ∉ Ico lo M := by simp
        rw [hU, sum_insert hnm, hwin, add_comm]
      by_cases hc : cand10 N = true
      · rw [if_pos hc, if_pos hc, hgrow]
      · rw [if_neg hc, if_neg hc]
        have hU : Ico lo (M + 1) = insert lo (Ico (lo + 1) (M + 1)) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        have hnm : lo ∉ Ico (lo + 1) (M + 1) := by simp
        have hsplit : ∑ j ∈ Ico lo (M + 1), pop2 j =
            pop2 lo + ∑ j ∈ Ico (lo + 1) (M + 1), pop2 j := by
          rw [hU, sum_insert hnm]
        omega
    by_cases hEq : M0 = M + 1
    · subst hEq
      have hok := hchk.1
      rw [decide_eq_true_eq, if_pos h64, excessNat_eq (by omega)] at hok
      have hCC : (Icc 4 (M + 1 + 3)).filter (fun m => cand10 m = true) =
          (Ico 4 (N + 1)).filter (fun m => cand10 m = true) := by
        have h1 : M + 1 + 3 = N := by omega
        rw [h1, hIcc_eq, hIco_eq]
      dsimp only
      rw [hCC, ← hcc', ← hcs']
      have hlo_eq : M + 1 - (if cand10 N = true then ccnt + 1 else ccnt) =
          (if cand10 N = true then lo else lo + 1) := by omega
      rw [hlo_eq, ← hwin']
      exact hok
    · exact checkMid1024Aux_inv steps (M + 1) _ _ _ _ (by omega)
        (by rwa [show N + 1 = M + 1 + 4 by omega] at hcc')
        (by rwa [show N + 1 = M + 1 + 4 by omega] at hcs')
        hlo' hwin' hchk.2 M0 (by omega) (by omega) h64

private lemma region2 {n : ℕ} (hn : 1 ≤ n) (hlo : 64 ≤ c n - 3) (hhi : c n - 3 < 1024) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  set N := c n
  set M := N - 3
  have hN_eq : M + 3 = N := by have := c_ge_four n; omega
  set Q := (Icc 4 N).filter Nat.Prime
  set C := (Icc 4 N).filter (fun m => cand10 m = true)
  have hQC : Q ⊆ C := by
    intro p hp
    obtain ⟨hI, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hI, cand10_of_prime hpr (mem_Icc.mp hI).1⟩
  have hP_le : Q.card ≤ C.card := card_le_card hQC
  have hI_eq : Icc 4 N = (Icc 4 N).filter (fun m => ¬ m.Prime) ∪ Q := by
    ext x; simp only [Q, mem_union, mem_filter]
    by_cases hx : x.Prime
    · simp [hx]
    · simp [hx]
  have hdisj : Disjoint ((Icc 4 N).filter (fun m => ¬ m.Prime)) Q := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hnP : n + Q.card = M := by
    have := card_union_of_disjoint hdisj
    rw [← hI_eq, composites_card n hn] at this
    have hIc : (Icc 4 N).card = M := by rw [Nat.card_Icc]; omega
    omega
  have hIco_sub : Ico n M ⊆ Ico (M - C.card) M := by
    intro j hj
    have := mem_Ico.mp hj
    exact mem_Ico.mpr ⟨by omega, this.2⟩
  have hmid := checkMid1024Aux_inv 1023 0 0 0 0 0 (by decide)
    (by simp) (by simp) rfl (by simp) checkMid1024_ok M (by omega) (by omega) hlo
  dsimp only at hmid
  rw [hN_eq] at hmid
  apply h1_of_s2_bound hn
  dsimp only
  have h1 := sum_le_sum_subset_nat hQC (fun q => pop2 (3 + q) - 1)
  have h2 := sum_le_sum_subset_nat hIco_sub pop2
  dsimp only [Q, C] at h1 h2
  change 2 * ((∑ q ∈ (Icc 4 N).filter Nat.Prime, (pop2 (3 + q) - 1)) +
      ∑ j ∈ Ico n M, pop2 j) ≤ excess M
  omega

/-! ### Region 3: 22 block-30 checkpoints covering 1024 <= M < 16384 -/

private def bridgeChecks : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (1024, 1166, 10, 39), (1167, 1286, 10, 43), (1287, 1436, 10, 48),
    (1437, 1526, 10, 51), (1527, 1586, 10, 53), (1587, 1736, 10, 58),
    (1737, 1886, 10, 63), (1887, 2006, 10, 67), (2007, 2047, 10, 69),
    (2048, 2516, 11, 84), (2517, 2846, 11, 95), (2847, 3236, 11, 108),
    (3237, 3746, 11, 125), (3747, 4095, 11, 137), (4096, 5186, 12, 173),
    (5187, 6236, 12, 208), (6237, 7556, 12, 252), (7557, 8191, 12, 274),
    (8192, 10526, 13, 351), (10527, 12866, 13, 429), (12867, 15746, 13, 525),
    (15747, 16383, 13, 547) ]

private def checkBridgeAux : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, _, [] => true
  | curK, acc, (a, b, L, K) :: rest =>
    if curK <= K then
      let acc' := sumBlock30Aux (K - curK) curK acc
      let ok := (2 ^ L <= a) && (b < 2 ^ (L + 1)) && (b + 3 <= 30 * K - 1) &&
                (2 * acc' * (2 * L + 1) <= excessNat a)
      ok && checkBridgeAux K acc' rest
    else false

private lemma checkBridge_ok : checkBridgeAux 0 0 bridgeChecks = true := by
  decide +kernel

private lemma sumBlock30Aux_add (k1 k2 : ℕ) (h : k1 ≤ k2) :
    sumBlock30Aux (k2 - k1) k1 (sumBlock30Aux k1 0 0) = sumBlock30Aux k2 0 0 := by
  rw [sumBlock30Aux_eq, sumBlock30Aux_eq, sumBlock30Aux_eq, zero_add, zero_add]
  have h1 : ∑ i ∈ range k1, block30 (0 + i) = ∑ i ∈ range k1, block30 i :=
    sum_congr rfl fun i _ => by simp
  have h2 : ∑ i ∈ range k2, block30 (0 + i) = ∑ i ∈ range k2, block30 i :=
    sum_congr rfl fun i _ => by simp
  rw [h1, h2]
  have hsplit : ∑ i ∈ range k2, block30 i =
      (∑ i ∈ range k1, block30 i) + ∑ i ∈ Ico k1 k2, block30 i := by
    have hU : range k2 = range k1 ∪ Ico k1 k2 := by
      ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    have hD : Disjoint (range k1) (Ico k1 k2) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := mem_range.mp hx1; have := (mem_Ico.mp hx2).1; omega
    rw [hU, sum_union hD]
  rw [hsplit]
  congr 1
  have himg : (range (k2 - k1)).image (fun i => k1 + i) = Ico k1 k2 := by
    ext x; simp only [mem_image, mem_range, mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨x - k1, by omega, by omega⟩
  rw [← himg, sum_image]
  intro i _ j _ hij; dsimp only at hij; omega

private lemma checkBridgeAux_sound :
    ∀ (curK : ℕ) (xs : List (ℕ × ℕ × ℕ × ℕ)),
      checkBridgeAux curK (sumBlock30Aux curK 0 0) xs = true →
      ∀ e ∈ xs,
        2 ^ e.2.2.1 ≤ e.1 ∧ e.2.1 < 2 ^ (e.2.2.1 + 1) ∧ e.2.1 + 3 ≤ 30 * e.2.2.2 - 1 ∧
          2 * sumBlock30Aux e.2.2.2 0 0 * (2 * e.2.2.1 + 1) ≤ excessNat e.1
  | _, [], _, _, he => by cases he
  | curK, (a, b, L, K) :: rest, hchk, e, he => by
    unfold checkBridgeAux at hchk
    by_cases hle : curK ≤ K
    · rw [if_pos hle] at hchk
      dsimp only at hchk
      rw [sumBlock30Aux_add curK K hle, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp he with rfl | hmem
      · have h1 := hchk.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
      · exact checkBridgeAux_sound K rest hchk.2 e hmem
    · rw [if_neg hle] at hchk
      exact absurd hchk (by decide)

private def checkContig : ℕ → List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | cur, [] => cur
  | cur, (a, b, _, _) :: rest =>
    if a == cur && cur <= b then checkContig (b + 1) rest else 0

private lemma checkContig_bridge : checkContig 1024 bridgeChecks = 16384 := by decide

private lemma checkContig_covers :
    ∀ (cur : ℕ) (xs : List (ℕ × ℕ × ℕ × ℕ)) (M : ℕ),
      cur ≤ M → M < checkContig cur xs → ∃ e ∈ xs, e.1 ≤ M ∧ M ≤ e.2.1
  | cur, [], M, h1, h2 => by simp [checkContig] at h2; omega
  | cur, (a, b, L, K) :: rest, M, h1, h2 => by
    unfold checkContig at h2
    by_cases hcond : (a == cur && cur <= b) = true
    · rw [if_pos hcond] at h2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      by_cases hMb : M ≤ b
      · exact ⟨(a, b, L, K), List.mem_cons.mpr (Or.inl rfl), by omega, hMb⟩
      · obtain ⟨e, he, hlo, hhi⟩ := checkContig_covers (b + 1) rest M (by omega) h2
        exact ⟨e, List.mem_cons_of_mem _ he, hlo, hhi⟩
    · rw [if_neg hcond] at h2
      omega

private lemma bridge_covers {M : ℕ} (hlo : 1024 ≤ M) (hhi : M < 16384) :
    ∃ e ∈ bridgeChecks, e.1 ≤ M ∧ M ≤ e.2.1 :=
  checkContig_covers 1024 bridgeChecks M hlo (by rwa [checkContig_bridge])

private lemma excess_mono_same_log {a M : ℕ} (ha : a ≤ M) (hlog : Nat.log 2 a = Nat.log 2 M) :
    excess a ≤ excess M := by
  unfold excess
  rw [hlog]
  refine sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.div_le_div_right ha)

private lemma region3 {n : ℕ} (hn : 1 ≤ n) (hlo : 1024 ≤ c n - 3) (hhi : c n - 3 < 16384) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  set N := c n
  set M := N - 3
  have hN_eq : M + 3 = N := by have := c_ge_four n; omega
  obtain ⟨⟨a, b, L, K⟩, hmem, haM, hMb⟩ := bridge_covers hlo hhi
  have hsound := checkBridgeAux_sound 0 bridgeChecks checkBridge_ok (a, b, L, K) hmem
  dsimp only at haM hMb hsound
  rcases hsound with ⟨h2La, hb2L, hbK, hbound⟩
  have hlogM : Nat.log 2 M = L := by
    apply le_antisymm
    · have hMlt : M < 2 ^ (L + 1) := lt_of_le_of_lt hMb hb2L
      have := Nat.log_lt_of_lt_pow (by omega : M ≠ 0) hMlt
      omega
    · exact Nat.le_log_of_pow_le (by decide) (le_trans h2La haM)
  have hloga : Nat.log 2 a = L := by
    apply le_antisymm
    · have halt : a < 2 ^ (L + 1) := lt_of_le_of_lt (le_trans haM hMb) hb2L
      have ha_ne : a ≠ 0 := by
        have hpos : 0 < 2 ^ L := by positivity
        omega
      have := Nat.log_lt_of_lt_pow ha_ne halt
      omega
    · exact Nat.le_log_of_pow_le (by decide) h2La
  have ha_lt : a < 2 ^ 18 := by
    have h18 : 16384 < 2 ^ 18 := by decide
    omega
  rw [excessNat_eq ha_lt] at hbound
  have hP_le : ((Icc 4 N).filter Nat.Prime).card ≤ sumBlock30Aux K 0 0 :=
    card_prime_Icc_le_sumBlock30 (le_trans (by omega : N ≤ b + 3) hbK)
  have hex_le : excess a ≤ excess M := excess_mono_same_log haM (hloga.trans hlogM.symm)
  apply h1_of_P_bound hn (by omega)
  dsimp only
  rw [show c n - 3 = M from rfl, hlogM]
  calc
    2 * ((Icc 4 N).filter Nat.Prime).card * (2 * L + 1)
        ≤ 2 * sumBlock30Aux K 0 0 * (2 * L + 1) := by nlinarith
    _ ≤ excess a := hbound
    _ ≤ excess M := hex_le

/-! ## Section 6: Elementary centralBinom prime bound and Region 4 (M >= 16384) -/

private def pi (N : ℕ) : ℕ :=
  ((Icc 1 N).filter Nat.Prime).card

private lemma prod_primes_dvd :
    ∀ {S : Finset ℕ} {M : ℕ},
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p ∣ M) → (∏ p ∈ S, p) ∣ M := by
  intro S M
  induction S using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert p S hnm ih =>
    intro hP hD
    rw [prod_insert hnm]
    have hp : p.Prime := hP p (mem_insert_self p S)
    have hp_dvd : p ∣ M := hD p (mem_insert_self p S)
    have hS_dvd : (∏ q ∈ S, q) ∣ M :=
      ih (fun q hq => hP q (mem_insert_of_mem hq)) (fun q hq => hD q (mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hd
      obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finset_prod_iff id).mp hd
      have hqP : q.Prime := hP q (mem_insert_of_mem hqS)
      rcases hqP.eq_one_or_self_of_dvd p hpq with h1 | h2
      · exact absurd h1 hp.ne_one
      · exact hnm (h2 ▸ hqS)
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hS_dvd

private lemma pi_step_centralBinom (m : ℕ) (hm : 2 ≤ m) :
    Nat.log 2 m * (pi (2 * m) - pi m) ≤ 2 * m := by
  set S := (Ioc m (2 * m)).filter Nat.Prime
  have hIcc : Icc 1 (2 * m) = Icc 1 m ∪ Ioc m (2 * m) := by
    ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 m) (Ioc m (2 * m)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
  have hcard : pi (2 * m) = pi m + S.card := by
    unfold pi
    rw [hIcc, filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  have hsub_card : pi (2 * m) - pi m = S.card := by omega
  rw [hsub_card]
  have hdvd : (∏ p ∈ S, p) ∣ Nat.centralBinom m := by
    apply prod_primes_dvd (fun p hp => (mem_filter.mp hp).2)
    intro p hp
    have hI := mem_Ioc.mp (mem_filter.mp hp).1
    have hpr := (mem_filter.mp hp).2
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact hpr.dvd_choose hI.1 (by omega) hI.2
  have hle_cb : (∏ p ∈ S, p) ≤ 2 ^ (2 * m) := by
    calc
      ∏ p ∈ S, p ≤ Nat.centralBinom m := Nat.le_of_dvd (Nat.centralBinom_pos m) hdvd
      _ ≤ 4 ^ m := Nat.centralBinom_le_four_pow m
      _ = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have hpow_le : (2 ^ Nat.log 2 m) ^ S.card ≤ ∏ p ∈ S, p := by
    calc
      (2 ^ Nat.log 2 m) ^ S.card = ∏ _p ∈ S, 2 ^ Nat.log 2 m := by simp
      _ ≤ ∏ p ∈ S, p := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
        have hpm : m < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
        exact (Nat.pow_log_le_self 2 (by omega)).trans hpm.le
  have h2pow : 2 ^ (Nat.log 2 m * S.card) ≤ 2 ^ (2 * m) := by
    rw [pow_mul]
    exact hpow_le.trans hle_cb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow

private lemma pi_eq_two_add_Icc4 {N : ℕ} (hN : 4 ≤ N) :
    pi N = 2 + ((Icc 4 N).filter Nat.Prime).card := by
  unfold pi
  have hU : Icc 1 N = Icc 1 3 ∪ Icc 4 N := by
    ext x; simp only [mem_Icc, mem_union]; omega
  have hD : Disjoint (Icc 1 3) (Icc 4 N) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
  rw [hU, filter_union, card_union_of_disjoint (hD.mono (filter_subset _ _) (filter_subset _ _))]
  have h23 : ((Icc 1 3).filter Nat.Prime).card = 2 := by decide
  rw [h23]

private lemma sumBlock30_10 : sumBlock30Aux 10 0 0 = 60 := by decide +kernel
private lemma sumBlock30_18 : sumBlock30Aux 18 0 0 = 97 := by decide +kernel

private lemma seventeen_sq_le_24_pow (L : ℕ) (hL : 9 ≤ L) :
    17 * L ^ 2 ≤ 24 * 2 ^ L := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases h8 : L = 8
    · subst h8; decide
    · have h9 : 9 ≤ L := by omega
      have hIH := ih h9
      have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
      have hsq : (L + 1) ^ 2 ≤ 2 * L ^ 2 := by nlinarith
      nlinarith

private lemma pi_upper_bound (N : ℕ) (hN : 256 ≤ N) :
    4 * pi N * (Nat.log 2 N - 2) ≤ 9 * N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsmall : N < 512
    · have hlog : Nat.log 2 N = 8 := by
        apply le_antisymm
        · have := Nat.log_lt_of_lt_pow (by omega : N ≠ 0) (by omega : N < 2 ^ 9)
          omega
        · exact Nat.le_log_of_pow_le (by decide) hN
      rw [hlog, pi_eq_two_add_Icc4 (by omega)]
      by_cases h299 : N ≤ 299
      · have hle := card_prime_Icc_le_sumBlock30 (N := N) (K := 10) (by omega)
        rw [sumBlock30_10] at hle
        omega
      · have hle := card_prime_Icc_le_sumBlock30 (N := N) (K := 18) (by omega)
        rw [sumBlock30_18] at hle
        omega
    · have hN512 : 512 ≤ N := by omega
      set L := Nat.log 2 N
      have hL9 : 9 ≤ L := Nat.le_log_of_pow_le (by decide) hN512
      have h2L : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
      have hNlt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) N
      set m := (N + 1) / 2
      have hm256 : 256 ≤ m := by omega
      have hm_lt : m < N := by omega
      have hN_le_2m : N ≤ 2 * m := by omega
      have h2m_le : 2 * m ≤ N + 1 := by omega
      set lm := Nat.log 2 m
      have hlm_ge : L - 1 ≤ lm := by
        apply Nat.le_log_of_pow_le (by decide)
        have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
          cases hL : L with
          | zero => omega
          | succ L' => simp [pow_succ, mul_comm]
        have hm_def : m = (N + 1) / 2 := rfl
        omega
      have hlm_le : lm ≤ L := Nat.log_mono_right (by omega)
      have hIH : 4 * pi m * (lm - 2) ≤ 9 * m := ih m hm_lt hm256
      have hstep : lm * (pi (2 * m) - pi m) ≤ 2 * m := pi_step_centralBinom m (by omega)
      have hpi_mono : pi N ≤ pi (2 * m) := by
        unfold pi
        apply card_le_card
        intro p hp
        obtain ⟨hI, hpr⟩ := mem_filter.mp hp
        have hI1 := (mem_Icc.mp hI).1
        have hI2 := (mem_Icc.mp hI).2
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hI1, by omega⟩, hpr⟩
      have hpi_split : pi m ≤ pi (2 * m) := by
        unfold pi
        apply card_le_card
        intro p hp
        obtain ⟨hI, hpr⟩ := mem_filter.mp hp
        have hI1 := (mem_Icc.mp hI).1
        have hI2 := (mem_Icc.mp hI).2
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hI1, by omega⟩, hpr⟩
      have hcomb : 4 * pi (2 * m) * lm * (lm - 2) ≤ m * (17 * lm - 16) := by
        have h1 : 4 * pi (2 * m) = 4 * pi m + 4 * (pi (2 * m) - pi m) := by omega
        have h2 : 4 * pi (2 * m) * lm * (lm - 2) =
            (4 * pi m * (lm - 2)) * lm + 4 * (lm * (pi (2 * m) - pi m)) * (lm - 2) := by
          rw [h1]; ring
        rw [h2]
        have h3 : (4 * pi m * (lm - 2)) * lm ≤ (9 * m) * lm := Nat.mul_le_mul_right _ hIH
        have h4 : 4 * (lm * (pi (2 * m) - pi m)) * (lm - 2) ≤ 4 * (2 * m) * (lm - 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep)
        have h5 : 9 * m * lm + 4 * (2 * m) * (lm - 2) = m * (17 * lm - 16) := by
          have hlm2 : 2 ≤ lm := by omega
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hlm2
          have ht1 : lm - 2 = t := by omega
          have ht2 : 17 * lm - 16 = 17 * t + 18 := by omega
          rw [ht1, ht2, ht]
          ring
        omega
      have halg : m * (L - 2) * (17 * lm - 16) ≤ 9 * N * lm * (lm - 2) := by
        obtain ⟨t, htL⟩ := Nat.exists_eq_add_of_le hL9
        have hL2_eq : L - 2 = t + 7 := by omega
        have hlm_cases : lm = L - 1 ∨ lm = L := by omega
        rcases hlm_cases with hlm_eq | hlm_eq
        · have hlm_t : lm = t + 8 := by omega
          have hlm2_t : lm - 2 = t + 6 := by omega
          have h17_t : 17 * lm - 16 = 17 * t + 120 := by omega
          rw [hL2_eq, hlm2_t, h17_t, hlm_t]
          have hstep1 : 2 * (m * (t + 7) * (17 * t + 120)) ≤
              (N + 1) * ((t + 7) * (17 * t + 120)) := by
            have : 2 * (m * (t + 7) * (17 * t + 120)) = (2 * m) * ((t + 7) * (17 * t + 120)) := by ring
            rw [this]
            exact Nat.mul_le_mul_right _ h2m_le
          have hstep2 : (N + 1) * ((t + 7) * (17 * t + 120)) ≤
              2 * (9 * N * (t + 8) * (t + 6)) := by
            have hA : (t + 7) * (17 * t + 120) = 17 * t ^ 2 + 239 * t + 840 := by ring
            have hB : 2 * (9 * N * (t + 8) * (t + 6)) =
                N * (17 * t ^ 2 + 239 * t + 840) + N * (t ^ 2 + 13 * t + 24) := by ring
            have hC : (N + 1) * (17 * t ^ 2 + 239 * t + 840) =
                N * (17 * t ^ 2 + 239 * t + 840) + (17 * t ^ 2 + 239 * t + 840) := by ring
            have hD : 17 * t ^ 2 + 239 * t + 840 ≤ 512 * (t ^ 2 + 13 * t + 24) := by nlinarith
            have hE : 512 * (t ^ 2 + 13 * t + 24) ≤ N * (t ^ 2 + 13 * t + 24) :=
              Nat.mul_le_mul_right _ hN512
            rw [hA, hB, hC]
            exact Nat.add_le_add_left (hD.trans hE) _
          omega
        · have hlm_t : lm = t + 9 := by omega
          have hlm2_t : lm - 2 = t + 7 := by omega
          have h17_t : 17 * lm - 16 = 17 * t + 137 := by omega
          rw [hL2_eq, hlm2_t, h17_t, hlm_t]
          have hbase : 2 * (m * (17 * t + 137)) ≤ 2 * (9 * N * (t + 9)) := by
            have h1 : 2 * (m * (17 * t + 137)) = (2 * m) * (17 * t + 137) := by ring
            have h2 : (2 * m) * (17 * t + 137) ≤ (N + 1) * (17 * t + 137) :=
              Nat.mul_le_mul_right _ h2m_le
            have h3 : (N + 1) * (17 * t + 137) ≤ 2 * (9 * N * (t + 9)) := by nlinarith
            omega
          have hbase' : m * (17 * t + 137) ≤ 9 * N * (t + 9) := by omega
          have hmul7 := Nat.mul_le_mul_right (t + 7) hbase'
          have hL_eq : m * (t + 7) * (17 * t + 137) = m * (17 * t + 137) * (t + 7) := by ring
          rw [hL_eq]
          exact hmul7
      have hfac_pos : 0 < lm * (lm - 2) := Nat.mul_pos (by omega) (by omega)
      have hmul_le : (4 * pi N * (L - 2)) * (lm * (lm - 2)) ≤ (9 * N) * (lm * (lm - 2)) := by
        calc
          (4 * pi N * (L - 2)) * (lm * (lm - 2))
              ≤ (4 * pi (2 * m) * lm * (lm - 2)) * (L - 2) := by
                have : (4 * pi N * (L - 2)) * (lm * (lm - 2)) =
                    (4 * pi N * lm * (lm - 2)) * (L - 2) := by ring
                rw [this]
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpi_mono)))
          _ ≤ (m * (17 * lm - 16)) * (L - 2) := Nat.mul_le_mul_right _ hcomb
          _ = m * (L - 2) * (17 * lm - 16) := by ring
          _ ≤ 9 * N * lm * (lm - 2) := halg
          _ = (9 * N) * (lm * (lm - 2)) := by ring
      exact Nat.le_of_mul_le_mul_right hmul_le hfac_pos

private lemma region4 {n : ℕ} (hn : 1 ≤ n) (hM : 16384 ≤ c n - 3) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  set N := c n
  set M := N - 3
  set L := Nat.log 2 M
  have hN_eq : N = M + 3 := by have := c_ge_four n; omega
  have hL14 : 14 ≤ L := Nat.le_log_of_pow_le (by decide) hM
  have hlog_le : L ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
  have hpi := pi_upper_bound N (by omega)
  rw [pi_eq_two_add_Icc4 (by omega)] at hpi
  set P := ((Icc 4 N).filter Nat.Prime).card
  have h4P : 4 * P * (L - 2) ≤ 9 * M := by
    have h1 : 4 * (2 + P) * (L - 2) ≤ 4 * (2 + P) * (Nat.log 2 N - 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 4 * (2 + P) * (L - 2) ≤ 9 * (M + 3) := by omega
    have h3 : 4 * (2 + P) * (L - 2) = 8 * (L - 2) + 4 * P * (L - 2) := by ring
    omega
  have hex : (L - 3) * M + L + 2 ≤ excess M := excess_ge M (by omega)
  apply h1_of_P_bound hn (by omega)
  dsimp only
  change 2 * P * (2 * L + 1) ≤ excess M
  have hpos : 0 < 2 * (L - 2) := by omega
  have hmul : 2 * (L - 2) * (2 * P * (2 * L + 1)) ≤ 2 * (L - 2) * excess M := by
    have hL2 : 2 * (L - 2) * (2 * P * (2 * L + 1)) = (4 * P * (L - 2)) * (2 * L + 1) := by ring
    have hpoly : 9 * (2 * L + 1) ≤ 2 * (L - 2) * (L - 3) := by
      obtain ⟨t, htL⟩ := Nat.exists_eq_add_of_le hL14
      have h1 : L - 2 = t + 12 := by omega
      have h2 : L - 3 = t + 11 := by omega
      rw [h1, h2, htL]
      nlinarith
    calc
      2 * (L - 2) * (2 * P * (2 * L + 1))
          = (4 * P * (L - 2)) * (2 * L + 1) := hL2
      _ ≤ (9 * M) * (2 * L + 1) := Nat.mul_le_mul_right _ h4P
      _ = (9 * (2 * L + 1)) * M := by ring
      _ ≤ (2 * (L - 2) * (L - 3)) * M := Nat.mul_le_mul_right _ hpoly
      _ = 2 * (L - 2) * ((L - 3) * M) := by ring
      _ ≤ 2 * (L - 2) * excess M := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_left hmul hpos

private theorem main_H1 : H1 := by
  intro n hn
  by_cases h1 : c n ≤ 66
  · exact region1 hn h1
  · by_cases h2 : c n - 3 < 1024
    · exact region2 hn (by omega) h2
    · by_cases h3 : c n - 3 < 16384
      · exact region3 hn (by omega) h3
      · exact region4 hn (by omega)

end OeisA203533H1

theorem OMA.solution : OMA.R_oeis_a203533_R2.H1 := OeisA203533H1.main_H1
