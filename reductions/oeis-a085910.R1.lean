import OMAStatements.S_oeis_a085910
import Mathlib

-- Credit: @para1lel

namespace OMA.R_oeis_a085910_R1

open OMA.S_oeis_a085910 (a primeGap)

private noncomputable abbrev pr := Nat.nth Nat.Prime

private theorem pr_mono : StrictMono pr := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem pr_positive (n : ℕ) (hn : 1 ≤ n) : (pr n).Prime ∧ pr n ≠ 2 := by
  refine ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n, ?_⟩
  have h := pr_mono (show 0 < n by omega)
  change Nat.nth Nat.Prime 0 < pr n at h
  rw [Nat.nth_prime_zero_eq_two] at h
  omega

private theorem positive_index {q : ℕ} (hp : q.Prime) (hq : q ≠ 2) :
    ∃ n, 1 ≤ n ∧ pr n = q := by
  obtain ⟨n, hn⟩ := Nat.exists_lt_card_nth_eq hp
  refine ⟨n, ?_, hn.2⟩
  by_contra! h
  have hz : n = 0 := by omega
  rw [hz, Nat.nth_prime_zero_eq_two] at hn
  exact hq hn.2.symm

private abbrev Eligible (n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≠ n ∧ primeGap k = primeGap n ∧ ∀ i : ℕ, 1 ≤ i → i < n → a i ≠ pr k

private abbrev choices (n : ℕ) : Set ℕ := {q | ∃ k, Eligible n k ∧ q = pr k}

private theorem greedy {n : ℕ} (hn : 1 ≤ n) : a n = sInf (choices n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, a]
  congr 1
  ext q
  constructor
  · rintro ⟨k, hk, hne, he, hg, hu⟩
    exact ⟨k, ⟨hk, hne, hg, fun i hi hil => by
      have h := hu ⟨i - 1, by omega⟩
      have hie : i - 1 + 1 = i := by omega
      rw [hie, he] at h
      exact h⟩, he⟩
  · rintro ⟨k, ⟨hk, hne, hg, hu⟩, he⟩
    exact ⟨k, hk, hne, he, hg, fun i => he.symm ▸ hu (i.val + 1) (by omega) (by have := i.isLt; omega)⟩

private theorem greedy_le {n k : ℕ} (hn : 1 ≤ n) (hk : Eligible n k) : a n ≤ pr k := by
  rw [greedy hn]
  exact Nat.sInf_le ⟨k, hk, rfl⟩

private theorem greedy_mem {n : ℕ} (hn : 1 ≤ n) (h : a n ≠ 0) :
    ∃ k, Eligible n k ∧ a n = pr k := by
  change a n ∈ choices n
  rw [greedy hn]
  apply Nat.sInf_mem
  by_contra! hne
  exact h (by rw [greedy hn, hne, Nat.sInf_empty])

private abbrev Pairs (n : ℕ) (f : ℕ → ℕ) : Prop :=
  1 ≤ f n ∧ f n ≠ n ∧ primeGap (f n) = primeGap n ∧ f (f n) = n ∧
  ∀ j, n < j → j < f n → primeGap j ≠ primeGap n

private theorem greedy_of_pairs (f : ℕ → ℕ) (hf : ∀ n, 1 ≤ n → Pairs n f) :
    ∀ n, 1 ≤ n → a n = pr (f n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨hnf, hne, hg, hr, hadj⟩ := hf n hn
    have hu : Eligible n (f n) := by
      refine ⟨hnf, hne, hg, ?_⟩
      intro i hi hin hei
      have hfi := pr_mono.injective ((ih i hin hi).symm.trans hei)
      have he := (hf i hi).2.2.2.1
      rw [hfi, hr] at he
      omega
    have hle := greedy_le hn hu
    have ha : a n ≠ 0 := by
      rw [greedy hn]
      have hm := Nat.sInf_mem (show (choices n).Nonempty from ⟨pr (f n), f n, hu, rfl⟩)
      obtain ⟨k, hk, he⟩ := hm
      rw [he]
      exact (pr_positive k hk.1).1.ne_zero
    obtain ⟨k, hk, he⟩ := greedy_mem hn ha
    rw [he] at hle
    have hkf : k ≤ f n := pr_mono.le_iff_le.1 hle
    suffices k = f n by rw [he, this]
    by_contra! hkn
    have hstrict : k < f n := by omega
    by_cases hnk : n < k
    · exact hadj k hnk hstrict hk.2.2.1
    have hkn' : k < n := by have := hk.2.1; omega
    obtain ⟨hfk, _, hgk, hrec, hak⟩ := hf k hk.1
    by_cases hfn : f k < n
    · exact hk.2.2.2 (f k) hfk hfn ((ih (f k) hfn hfk).trans (congrArg pr hrec))
    by_cases hfn' : f k = n
    · rw [hfn'] at hrec
      exact hkn hrec.symm
    exact hak n hkn' (by omega) hk.2.2.1.symm

private theorem bij_of_pairs (f : ℕ → ℕ) (hf : ∀ n, 1 ≤ n → Pairs n f) :
    type_of% @OMA.S_oeis_a085910.main := by
  have ha := greedy_of_pairs f hf
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [ha n hn]
    exact pr_positive _ (hf n hn).1
  · intro m hm n hn he
    rw [ha m hm, ha n hn] at he
    have h := congrArg f (pr_mono.injective he)
    rwa [(hf m hm).2.2.2.1, (hf n hn).2.2.2.1] at h
  · intro q hq
    obtain ⟨n, hn, he⟩ := positive_index hq.1 hq.2
    have hfp := (hf n hn).1
    exact ⟨f n, hfp, (ha (f n) hfp).trans ((congrArg pr (hf n hn).2.2.2.1).trans he)⟩

private theorem pairs_of_total (h : ∀ n : ℕ, 1 ≤ n → a n ≠ 0) :
    ∃ f : ℕ → ℕ, ∀ n, 1 ≤ n → Pairs n f := by
  classical
  have hex : ∀ n, 1 ≤ n → ∃ k, Eligible n k ∧ a n = pr k := fun n hn =>
    greedy_mem hn (h n hn)
  let f : ℕ → ℕ := fun n => if hn : 1 ≤ n then Classical.choose (hex n hn) else 0
  have hf : ∀ n, 1 ≤ n → Eligible n (f n) ∧ a n = pr (f n) := by
    intro n hn
    dsimp only [f]
    rw [dif_pos hn]
    exact Classical.choose_spec (hex n hn)
  have hfi : ∀ {i j}, 1 ≤ i → 1 ≤ j → f i = f j → i = j := by
    intro i j hi hj he
    rcases lt_trichotomy i j with hlt | hij | hgt
    · exact False.elim ((hf j hj).1.2.2.2 i hi hlt ((hf i hi).2.trans (congrArg pr he)))
    · exact hij
    · exact False.elim ((hf i hi).1.2.2.2 j hj hgt ((hf j hj).2.trans (congrArg pr he.symm)))
  have local_pair : ∀ n, 1 ≤ n →
      (∀ i, 1 ≤ i → i < n → f i = n → f n = i) ∧
      (f n < n → f (f n) = n) ∧
      (∀ j, n < j → j < f n → primeGap j ≠ primeGap n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      obtain ⟨⟨hfn, hne, hg, hu⟩, ha⟩ := hf n hn
      have back : f n < n → f (f n) = n := by
        intro hlt
        let k := f n
        have hk : 1 ≤ k := hfn
        have hkn : k < n := hlt
        have hgap : primeGap k = primeGap n := hg
        have hfk := (hf k hk).1.1
        by_cases hbelow : f k < n
        · have hused : f (f k) = k := by
            rcases lt_trichotomy (f k) k with h₁ | h₂ | h₃
            · exact (ih k hkn hk).2.1 h₁
            · exact False.elim ((hf k hk).1.2.1 h₂)
            · exact (ih (f k) hbelow hfk).1 k hk h₃ rfl
          exact False.elim (hu (f k) hfk hbelow ((hf (f k) hfk).2.trans (congrArg pr hused)))
        change f k = n
        rcases lt_or_eq_of_le (Nat.le_of_not_gt hbelow) with hlt | he
        · exact False.elim ((ih k hkn hk).2.2 n hkn hlt hgap.symm)
        · exact he.symm
      have prev : ∀ i, 1 ≤ i → i < n → f i = n → f n = i := by
        intro i hi hin hinf
        have hgi : primeGap i = primeGap n := by
          have he := (hf i hi).1.2.2.1
          rw [hinf] at he
          exact he.symm
        have hui : ∀ j, 1 ≤ j → j < n → a j ≠ pr i := by
          intro j hj hjn he
          have hji := pr_mono.injective ((hf j hj).2.symm.trans he)
          have he' : f i = j := by
            rcases lt_trichotomy j i with hlt | heq | hgt
            · exact (ih i hin hi).1 j hj hlt hji
            · exact False.elim ((hf j hj).1.2.1 (hji.trans heq.symm))
            · exact hji ▸ (ih j hjn hj).2.1 (hji.symm ▸ hgt)
          omega
        have hle := greedy_le hn (show Eligible n i from ⟨hi, by omega, hgi, hui⟩)
        rw [ha] at hle
        have hkn : f n < n := lt_of_le_of_lt (pr_mono.le_iff_le.1 hle) hin
        exact hfi hfn hi ((back hkn).trans hinf.symm)
      refine ⟨prev, back, ?_⟩
      intro j hnj hjf hgj
      have huj : ∀ i, 1 ≤ i → i < n → a i ≠ pr j := by
        intro i hi hin he
        have hij := pr_mono.injective ((hf i hi).2.symm.trans he)
        have hgi := (hf i hi).1.2.2.1
        rw [hij, hgj] at hgi
        exact (ih i hin hi).2.2 n hin (hij.symm ▸ hnj) hgi
      have hle := greedy_le hn (show Eligible n j from ⟨by omega, by omega, hgj, huj⟩)
      rw [ha] at hle
      have := pr_mono.le_iff_le.1 hle
      omega
  refine ⟨f, fun n hn => ?_⟩
  obtain ⟨⟨hfn, hne, hg, _⟩, _⟩ := hf n hn
  refine ⟨hfn, hne, hg, ?_, (local_pair n hn).2.2⟩
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact (local_pair n hn).2.1 hl
  · exact (local_pair (f n) hfn).1 n hn hl rfl

/-- Whenever the greedy sequence has a choice at every positive step, its terms already form the desired permutation. -/
theorem total_iff : (type_of% @OMA.S_oeis_a085910.main) ↔ ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  constructor
  · exact fun h _ hn => (h.mapsTo hn).1.ne_zero
  · intro h
    obtain ⟨f, hf⟩ := pairs_of_total h
    exact bij_of_pairs f hf

/-- Every gap following an odd prime is even. -/
theorem gap_even {n : ℕ} (hn : 1 ≤ n) : primeGap n % 2 = 0 := by
  obtain ⟨hp, hne⟩ := pr_positive n hn
  obtain ⟨hq, hne'⟩ := pr_positive (n + 1) (by omega)
  have h₁ := hp.eq_two_or_odd.resolve_left hne
  have h₂ := hq.eq_two_or_odd.resolve_left hne'
  have hlt := pr_mono (show n < n + 1 by omega)
  change (pr (n + 1) - pr n) % 2 = 0
  omega

/-- At every positive index, the sequence swaps with its adjacent index in the same gap class. -/
theorem adjacent_swaps (h : ∀ n : ℕ, 1 ≤ n → a n ≠ 0) :
    ∃ f : ℕ → ℕ, ∀ n, 1 ≤ n → Pairs n f ∧ a n = pr (f n) := by
  obtain ⟨f, hf⟩ := pairs_of_total h
  exact ⟨f, fun n hn => ⟨hf n hn, greedy_of_pairs f hf n hn⟩⟩

/-- Consecutive pairing for the gap sizes divisible by four. -/
def H1 : Prop := ∃ f : ℕ → ℕ, ∀ n, 1 ≤ n → primeGap n % 4 = 0 →
  1 ≤ f n ∧ f n ≠ n ∧ primeGap (f n) = primeGap n ∧ f (f n) = n ∧
  ∀ j, n < j → j < f n → primeGap j ≠ primeGap n

/-- Consecutive pairing for the remaining gap sizes. -/
def H2 : Prop := ∃ f : ℕ → ℕ, ∀ n, 1 ≤ n → primeGap n % 4 ≠ 0 →
  1 ≤ f n ∧ f n ≠ n ∧ primeGap (f n) = primeGap n ∧ f (f n) = n ∧
  ∀ j, n < j → j < f n → primeGap j ≠ primeGap n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085910.main := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩
  let pair := fun n => if primeGap n % 4 = 0 then f n else g n
  apply bij_of_pairs pair
  intro n hn
  by_cases h : primeGap n % 4 = 0
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hf n hn h
    have he : primeGap (f n) % 4 = 0 := h₃ ▸ h
    simpa only [Pairs, pair, if_pos h, if_pos he] using And.intro h₁ (And.intro h₂ (And.intro h₃ (And.intro h₄ h₅)))
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hg n hn h
    have he : primeGap (g n) % 4 ≠ 0 := h₃ ▸ h
    simpa only [Pairs, pair, if_neg h, if_neg he] using And.intro h₁ (And.intro h₂ (And.intro h₃ (And.intro h₄ h₅)))

/-- The greedy rule gives a permutation exactly when all indices admit their adjacent gap partners. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a085910.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := pairs_of_total (total_iff.1 h)
    exact ⟨⟨f, fun n hn _ => hf n hn⟩, ⟨f, fun n hn _ => hf n hn⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_oeis_a085910_R1
