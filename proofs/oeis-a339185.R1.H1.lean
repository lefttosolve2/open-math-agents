import OMAReductions.R_oeis_a339185_R1

namespace A339185Certificate

open OMA.S_oeis_a339185

private abbrev NextPrime (p q : ℕ) : Prop :=
  p < q ∧ q.Prime ∧ ∀ j : Fin (q-p-1), ¬ (p+j.val+1).Prime

private def checked : List ℕ → Prop
  | p :: q :: ps => NextPrime p q ∧ checked (q :: ps)
  | _ => True

private def gapCheck (p q : ℕ) (ds : List ℕ) : Bool :=
  (List.range (q-p-1)).all fun j =>
    let d := ds.getD j 1
    decide (1 < d ∧ d < p+j+1 ∧ d ∣ p+j+1)

private theorem gap_of_divisors {p q : ℕ} (ds : List ℕ) (h : gapCheck p q ds = true) :
    ∀ j : Fin (q-p-1), ¬ (p+j.val+1).Prime := by
  intro j hp
  have hg := List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
  have hv : 1 < ds.getD j.val 1 ∧ ds.getD j.val 1 < p+j.val+1 ∧ ds.getD j.val 1 ∣ p+j.val+1 :=
    of_decide_eq_true hg
  rcases (Nat.dvd_prime hp).mp hv.2.2 with he | he <;> omega

private theorem nth_succ_of_next {i p q : ℕ} (h : Nat.nth Nat.Prime i = p)
    (hn : NextPrime p q) : Nat.nth Nat.Prime (i+1) = q := by
  obtain ⟨hpq, hq, hgap⟩ := hn
  let a := Nat.nth Nat.Prime (i+1)
  have ha : a.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i+1)
  have hpa : p < a := by
    rw [← h]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  change a = q
  apply le_antisymm
  · by_contra! hqa
    have hle := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) hqa hq
    omega
  · by_contra! haq
    let j : Fin (q-p-1) := ⟨a-p-1, by omega⟩
    have e : p+j.val+1 = a := by dsimp [j]; omega
    exact hgap j (by rw [e]; exact ha)

private theorem sum_succ (i n : ℕ) :
    consecSum i (n+1) = Nat.nth Nat.Prime i + consecSum (i+1) n := by
  unfold consecSum
  rw [Finset.sum_range_succ']
  simp [Nat.add_left_comm, Nat.add_comm]

private theorem sum_of_check (ps : List ℕ) (i : ℕ)
    (hfirst : ps ≠ [] → Nat.nth Nat.Prime i = ps.headD 0)
    (h : checked ps) : consecSum i ps.length = ps.sum := by
  induction ps generalizing i with
  | nil => simp [consecSum]
  | cons p tail ih =>
    have hp : Nat.nth Nat.Prime i = p := hfirst (by simp)
    rw [List.length_cons, sum_succ, hp, List.sum_cons]
    congr 1
    cases tail with
    | nil => simp [consecSum]
    | cons q qs =>
      have h' : NextPrime p q ∧ checked (q :: qs) := h
      exact ih (i+1) (fun _ => nth_succ_of_next hp h'.1) h'.2

private theorem certified_block (ps : List ℕ) (hp : (ps.headD 0).Prime)
    (h : checked ps) (fs : List ℕ) (hfprod : fs.prod = ps.sum)
    (hfprime : ∀ p ∈ fs, p.Prime) (hflen : fs.length = ps.length) :
    ∃ i : ℕ, (consecSum i ps.length).primeFactorsList.length = ps.length := by
  obtain ⟨i, _, hi⟩ := Nat.exists_lt_card_nth_eq (p := Nat.Prime) hp
  have hs := (Nat.primeFactorsList_unique hfprod hfprime).length_eq.symm.trans hflen
  exact ⟨i, (sum_of_check ps i (fun _ => hi) h) ▸ hs⟩

/- The twelve starting primes are from the table at https://oeis.org/A339185. -/

private theorem length_3 :
    ∃ i : ℕ, (consecSum i 3).primeFactorsList.length = 3 := by
  apply certified_block [137, 139, 149] (by norm_num) ?_ [5, 5, 17] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 11, 2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl <;> norm_num

private theorem length_4 :
    ∃ i : ℕ, (consecSum i 4).primeFactorsList.length = 4 := by
  apply certified_block [5, 7, 11, 13] (by norm_num) ?_ [2, 2, 3, 3] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num

private theorem length_5 :
    ∃ i : ℕ, (consecSum i 5).primeFactorsList.length = 5 := by
  apply certified_block [41, 43, 47, 53, 59] (by norm_num) ?_ [3, 3, 3, 3, 3] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 7, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem length_6 :
    ∃ i : ℕ, (consecSum i 6).primeFactorsList.length = 6 := by
  apply certified_block [109, 113, 127, 131, 137, 139] (by norm_num) ?_ [2, 2, 3, 3, 3, 7] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 7, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem length_7 :
    ∃ i : ℕ, (consecSum i 7).primeFactorsList.length = 7 := by
  apply certified_block [4253, 4259, 4261, 4271, 4273, 4283, 4289] (by norm_num) ?_ [3, 3, 3, 3, 3, 3, 41] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 5, 2, 17, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 7, 2, 11, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem length_8 :
    ∃ i : ℕ, (consecSum i 8).primeFactorsList.length = 8 := by
  apply certified_block [569, 571, 577, 587, 593, 599, 601, 607] (by norm_num) ?_ [2, 2, 2, 2, 2, 3, 7, 7] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 5, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 7, 2, 11, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 19, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 5, 2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem length_9 :
    ∃ i : ℕ, (consecSum i 9).primeFactorsList.length = 9 := by
  apply certified_block [23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131] (by norm_num) ?_ [3, 3, 3, 3, 3, 3, 3, 5, 19] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2, 17, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 5, 2, 47, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 41, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 29, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 61, 2, 3, 2, 19, 2, 5, 2, 3, 2, 101, 2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem length_10 :
    ∃ i : ℕ, (consecSum i 10).primeFactorsList.length = 10 := by
  apply certified_block [821, 823, 827, 829, 839, 853, 857, 859, 863, 877] (by norm_num) ?_ [2, 2, 2, 2, 2, 2, 2, 2, 3, 11] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 7, 2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem length_11 :
    ∃ i : ℕ, (consecSum i 11).primeFactorsList.length = 11 := by
  apply certified_block [405863, 405869, 405871, 405893, 405901, 405917, 405947, 405949, 405959, 405967, 405989] (by norm_num) ?_ [3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 31, 2, 3, 2, 349, 2, 11, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2, 13, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 5, 2, 71, 2, 3, 2, 11, 2, 29, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 101, 2, 3, 2, 7, 2, 5, 2, 3, 2, 89, 2, 137, 2, 3, 2, 5, 2, 7, 2, 3, 2, 41, 2, 17, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 67, 2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 313, 2, 3, 2, 5, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 29, 2, 19, 2, 3, 2, 11, 2, 7, 2, 3, 2, 181, 2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem length_12 :
    ∃ i : ℕ, (consecSum i 12).primeFactorsList.length = 12 := by
  apply certified_block [9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133] (by norm_num) ?_ [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 7] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 71, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 83, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 11, 2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 13, 2, 3, 2, 5, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 47, 2, 43, 2, 3, 2, 29, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 61, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 7, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 23, 2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem length_13 :
    ∃ i : ℕ, (consecSum i 13).primeFactorsList.length = 13 := by
  apply certified_block [1049173, 1049177, 1049183, 1049201, 1049219, 1049227, 1049239, 1049263, 1049281, 1049297, 1049333, 1049339, 1049387] (by norm_num) ?_ [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 11] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 131, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 59, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 83, 2, 3, 2, 673, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 89, 2, 3, 2, 5, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 41, 2, 293, 2, 3, 2, 7, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 13, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 61, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 491, 2, 13, 2, 3, 2, 809, 2, 5, 2, 3, 2, 7, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 5, 2, 67, 2, 3, 2, 17, 2, 7, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 151, 2, 3, 2, 211, 2, 5, 2, 3, 2, 71, 2, 139, 2, 3, 2, 5, 2, 641, 2, 3, 2, 7, 2, 11, 2, 3, 2, 199, 2, 23, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 193, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 631, 2, 3, 2, 37, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 653, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 61, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem length_14 :
    ∃ i : ℕ, (consecSum i 14).primeFactorsList.length = 14 := by
  apply certified_block [73009, 73013, 73019, 73037, 73039, 73043, 73061, 73063, 73079, 73091, 73121, 73127, 73133, 73141] (by norm_num) ?_ [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37] (by decide) ?_ (by decide)
  ·
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 13, 2, 3, 2, 5, 2, 103, 2, 3, 2, 7, 2, 199, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 43, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 3, 2, 31, 2, 89, 2, 3, 2, 7, 2, 5, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 107, 2, 3, 2, 5, 2, 7, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 19, 2, 3, 2, 67, 2, 13, 2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 113, 2, 3, 2, 5, 2, 11, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 83, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 7, 2, 3, 2] (by decide +kernel)⟩, ?_⟩
    refine ⟨⟨by decide, by norm_num, gap_of_divisors [2, 5, 2, 3, 2, 11, 2] (by decide +kernel)⟩, ?_⟩
    exact True.intro
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem finite_blocks (n : ℕ) (hlo : 2 < n) (hhi : n ≤ 14) :
    ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n := by
  interval_cases n
  · exact length_3
  · exact length_4
  · exact length_5
  · exact length_6
  · exact length_7
  · exact length_8
  · exact length_9
  · exact length_10
  · exact length_11
  · exact length_12
  · exact length_13
  · exact length_14

end A339185Certificate

theorem OMA.solution : OMA.R_oeis_a339185_R1.H1 := A339185Certificate.finite_blocks
