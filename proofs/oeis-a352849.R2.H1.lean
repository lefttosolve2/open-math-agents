import OMAReductions.R_oeis_a352849_R2

namespace OMA.R_oeis_a352849_R2
namespace GreedyHistory
open OMA.S_oeis_a352849

lemma transfer {m x z : ℕ} (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ x)
    (hc : x.Coprime z) : m.Coprime z := by
  by_contra hn
  obtain ⟨p, hp, hpm, hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hs p hp hpm, hpz⟩) hc

lemma seed_prime {m p : ℕ} (hp : p.Prime) (hm : 0 < m) (hle : m < p)
    (hs : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ p) : m = 1 := by
  by_contra h
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd h
  have he := (Nat.dvd_prime hp).mp (hs r hr hd)
  rcases he with he | he
  · exact hr.ne_one he
  · exact hle.not_ge (he ▸ Nat.le_of_dvd hm hd)

lemma order_history (t : ℕ) : ∀ x ∈ terms t, ∀ m : ℕ, 0 < m → m ≤ x →
    (∀ p : ℕ, p.Prime → p ∣ m → p ∣ x) → m ∈ terms t := by
  induction t with
  | zero =>
    intro x hx m hm hle hs
    rcases lt_or_eq_of_le hle with hlt | rfl
    · simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inr (seed_prime (by decide) hm hlt hs))
      · exact Or.inr (Or.inr (seed_prime (by decide) hm hlt hs))
      · omega
    · exact hx
  | succ t ih =>
    intro x hx m hm hle hs
    rcases List.mem_cons.mp hx with he | hx
    · subst x
      by_contra h
      have hn : m ∉ terms t := fun hm => h (List.mem_cons_of_mem _ hm)
      have hc := spec t
      have hb := choose_le hm hn (transfer hs hc.2.2.1) (transfer hs hc.2.2.2)
      exact h (List.mem_cons.mpr (Or.inl (by omega)))
    · exact List.mem_cons_of_mem _ (ih x hx m hm hle hs)

lemma first_three {j m : ℕ} (hj : 1 ≤ j) (hj3 : j ≤ 3) (hm : 0 < m) (hle : m ≤ a j)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ a j) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ a i = m := by
  rcases lt_or_eq_of_le hle with hlt | he
  · have h1 : a 1 = 1 := (lookup (t := 0) (by decide) (by decide)).symm
    have h2 : a 2 = 3 := (lookup (t := 0) (by decide) (by decide)).symm
    have h3 : a 3 = 5 := (lookup (t := 0) (by decide) (by decide)).symm
    have he : m = 1 := by
      interval_cases j
      · omega
      · rw [h2] at hlt hs
        exact seed_prime (by decide) hm hlt hs
      · rw [h3] at hlt hs
        exact seed_prime (by decide) hm hlt hs
    exact ⟨1, le_rfl, hj, h1.trans he.symm⟩
  · exact ⟨j, hj, le_rfl, he.symm⟩

lemma precedence {j m : ℕ} (hj : 1 ≤ j) (hm : 0 < m) (hle : m ≤ a j)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ a j) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ a i = m := by
  by_cases h : j ≤ 3
  · exact first_three hj h hm hle hs
  · let t := j - 3
    have ht : t + 3 = j := by dsimp [t]; omega
    obtain ⟨i, hi, hij, he⟩ := mem_index (order_history t _ (index_mem hj (le_of_eq ht.symm)) m hm hle hs)
    exact ⟨i, hi, ht ▸ hij, he⟩

lemma pos_coprime_index {t n : ℕ} (hn : n < 2) :
    (terms t).getD n 0 = a (t+3-n) := by
  rw [← lookup (t := t) (by omega) (by omega), List.getD_reverse _ (by rw [len]; omega), len]
  congr 1
  omega

lemma coprime_prev (t : ℕ) :
    (a (t+4)).Coprime (a (t+3)) ∧ (a (t+4)).Coprime (a (t+2)) := by
  have h := (spec t).2.2
  rw [pos_coprime_index (n := 0) (by decide), pos_coprime_index (n := 1) (by decide)] at h
  simpa only [at_next, Nat.sub_zero, Nat.reduceSubDiff] using h

lemma before_large_blocked {m t : ℕ} (hm : 0 < m)
    (hn : ∀ i : ℕ, 1 ≤ i → i ≤ t+3 → a i ≠ m) (hbig : m < a (t+4)) :
    ¬m.Coprime (a (t+3)) ∨ ¬m.Coprime (a (t+2)) := by
  by_contra! h
  have hu : m ∉ terms t := by
    intro hmem
    obtain ⟨i, hi, hii, he⟩ := mem_index hmem
    exact hn i hi hii he
  apply hbig.not_ge
  rw [at_next]
  apply choose_le hm hu
  · simpa only [pos_coprime_index (n := 0) (by decide), Nat.sub_zero] using h.1
  · simpa only [pos_coprime_index (n := 1) (by decide), Nat.reduceSubDiff] using h.2

end GreedyHistory

namespace GreedyHistory
open OMA.S_oeis_a352849

lemma absent_pow_blocker {p e n i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hin : i ≤ n)
    (hn : ∀ j, 1 ≤ j → j ≤ n → a j ≠ p^(e+1)) (hd : p ∣ a i) : a i < p^(e+1) := by
  by_contra! h
  obtain ⟨j, hj, hji, he⟩ := precedence hi (pow_pos hp.pos _) h (fun q hq hqm => by
    have heq := ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqm)).resolve_left hq.ne_one
    exact heq ▸ hd)
  exact hn j hj (hji.trans hin) he

lemma seed_le {i : ℕ} (hi : 1 ≤ i) (h : i ≤ 3) : a i ≤ 5 := by
  have hm := index_mem (t := 0) hi h
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

lemma power_bound {p e : ℕ} (hp : p.Prime) (hseed : 5 ≤ p^(e+1)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ p^(e+1) + 2 * (p^e-1) ∧ a i = p^(e+1) := by
  classical
  let m := p^(e+1)
  let N := m + 2 * (p^e-1)
  change ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ a i = m
  by_contra! hmiss
  let I := Finset.Icc 1 N
  let small := I.filter (fun i => a i < m)
  let blockers := I.filter (fun i => p ∣ a i)
  have hsmall : small.card ≤ m-1 := by
    have h := Finset.card_le_card_of_injOn (s := small) (t := Finset.Icc 1 (m-1)) a
      (fun i hi => by
        obtain ⟨hiI, hsm⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_Icc.mpr ⟨a_pos (Finset.mem_Icc.mp hiI).1, by omega⟩)
      (fun _ hi _ hj he => a_inj (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 he)
    simpa using h
  have hblock : blockers.card ≤ p^e-1 := by
    have h := Finset.card_le_card_of_injOn (s := blockers) (t := Finset.Icc 1 (p^e-1))
      (fun i => a i / p) (fun i hi => by
        obtain ⟨hiI, hd⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi0, hin⟩ := Finset.mem_Icc.mp hiI
        have hl := absent_pow_blocker hp hi0 hin hmiss hd
        have hdiv : a i / p < p^e := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using hl)
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (a_pos hi0) hd) hp.pos, (show a i / p ≤ p^e-1 by omega)⟩)
      (fun i hi j hj he => by
        obtain ⟨hiI, hdi⟩ := Finset.mem_filter.mp hi
        obtain ⟨hjI, hdj⟩ := Finset.mem_filter.mp hj
        apply a_inj (Finset.mem_Icc.mp hiI).1 (Finset.mem_Icc.mp hjI).1
        exact (Nat.div_mul_cancel hdi).symm.trans ((congrArg (· * p) he).trans (Nat.div_mul_cancel hdj)))
    simpa using h
  have cover : I ⊆ small ∪ (blockers.image (· + 1) ∪ blockers.image (· + 2)) := by
    intro i hi
    obtain ⟨hi0, hin⟩ := Finset.mem_Icc.mp hi
    by_cases hs : a i < m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hs⟩)
    · have hbig : m < a i := by have hne := hmiss i hi0 hin; omega
      have hi4 : 4 ≤ i := by
        by_contra! he
        have := seed_le hi0 (by omega)
        change 5 ≤ m at hseed
        omega
      let t := i-4
      have ht : t+4=i := by dsimp [t]; omega
      have hblocked := before_large_blocked (t := t) (m := m) (pow_pos hp.pos _)
        (fun j hj hjt => hmiss j hj (by omega)) (ht ▸ hbig)
      have dvd_of_block {x : ℕ} (h : ¬m.Coprime x) : p ∣ x := by
        by_contra hd
        exact h ((hp.coprime_iff_not_dvd.mpr hd).pow_left _)
      apply Finset.mem_union_right
      rcases hblocked with h | h
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨t+3, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, dvd_of_block h⟩, by omega⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨t+2, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, dvd_of_block h⟩, by omega⟩
  have hI : I.card = N := by simp [I]
  have htotal := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have hunion := Finset.card_union_le (blockers.image (·+1)) (blockers.image (·+2))
  have h1 : (blockers.image (·+1)).card ≤ blockers.card := Finset.card_image_le
  have h2 : (blockers.image (·+2)).card ≤ blockers.card := Finset.card_image_le
  dsimp [N] at hI
  omega

end GreedyHistory

namespace GreedyHistory
open OMA.S_oeis_a352849

lemma finite_next {t k : ℕ} {l : List ℕ} (he : terms t = l)
    (hv : 0 < k ∧ k ∉ l ∧ k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0))
    (low : ∀ i : Fin k, 0 < i.val → i.val ∈ l ∨
      ¬i.val.Coprime (l.getD 0 0) ∨ ¬i.val.Coprime (l.getD 1 0)) : terms (t+1) = k :: l := by
  rw [← he] at hv low
  have hk := choose_le hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  have hs := spec t
  have heq : next (terms t) = k := by
    apply le_antisymm hk
    by_contra! h
    exact (low ⟨_, h⟩ hs.1).elim hs.2.1 (fun hn => hn.elim (· hs.2.2.1) (· hs.2.2.2))
  rw [terms, heq, he]

lemma seeds : a 4 = 2 ∧ a 2 = 3 ∧ a 7 = 4 := by
  have h0 : terms 0 = [5,3,1] := rfl
  have h1 := finite_next (k := 2) h0 (by decide) (by decide)
  have h2 := finite_next (k := 7) h1 (by decide) (by decide)
  have h3 := finite_next (k := 9) h2 (by decide) (by decide)
  have h4 := finite_next (k := 4) h3 (by decide) (by decide)
  rw [← lookup (t := 1) (n := 4) (by decide) (by decide),
    ← lookup (t := 0) (n := 2) (by decide) (by decide),
    ← lookup (t := 4) (n := 7) (by decide) (by decide), h1, h0, h4]
  decide

/-- Every prime power has a linear first occurrence bound. The two corrections
account exactly for the exceptional seed terms above 2 or above 4. -/
lemma all_prime_powers {p e : ℕ} (hp : p.Prime) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ p^(e+1) + 2*(p^e-1) +
      (if p^(e+1) < 3 then 1 else 0) + (if p^(e+1) < 5 then 1 else 0) ∧ a i = p^(e+1) := by
  by_cases h5 : 5 ≤ p^(e+1)
  · simpa [show ¬p^(e+1)<3 by omega, show ¬p^(e+1)<5 by omega] using power_bound hp h5
  have hpos := pow_pos hp.pos e
  have hple : p ≤ p^(e+1) := by rw [pow_succ]; nlinarith [hp.two_le]
  have hcase : p^(e+1)=2 ∨ p^(e+1)=3 ∨ p^(e+1)=4 := by have := hp.two_le; omega
  rcases hcase with he | he | he
  · rw [he]; exact ⟨4, by decide, by simp, seeds.1⟩
  · rw [he]; exact ⟨2, by decide, by simp; omega, seeds.2.1⟩
  · have ht : 2 ≤ p^e := by
      by_contra! hs
      have ho : p^e=1 := by omega
      rw [pow_succ, ho, one_mul] at he
      exact (by decide : ¬Nat.Prime 4) (he ▸ hp)
    rw [he]; exact ⟨7, by decide, by simp; omega, seeds.2.2⟩
end GreedyHistory

namespace GreedyHistory
open OMA.S_oeis_a352849

lemma eventually_large (M : ℕ) : ∃ N : ℕ, ∀ i : ℕ, N ≤ i → M < a i := by
  classical
  let f (v : ℕ) := if h : ∃ i : ℕ, 1 ≤ i ∧ a i = v then Nat.find h else 0
  let B := (Finset.range (M+1)).sup f
  refine ⟨B+1, fun i hi => ?_⟩
  by_contra! hle
  have hi0 : 1 ≤ i := by omega
  have hx : ∃ j : ℕ, 1 ≤ j ∧ a j = a i := ⟨i, hi0, rfl⟩
  have hs := Nat.find_spec hx
  have he : f (a i) = i := by
    simpa [f, hx] using a_inj hs.1 hi0 hs.2
  have hb : f (a i) ≤ B := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  omega

/-- Omitting m eventually requires at least one blocker in every adjacent pair. -/
lemma permanent_block {m : ℕ} (hm : 0 < m)
    (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      ¬m.Coprime (a i) ∨ ¬m.Coprime (a (i+1)) := by
  obtain ⟨N, hN⟩ := eventually_large m
  refine ⟨N+2, fun i hi => ?_⟩
  let t := i-2
  have ht : t+2=i := by dsimp [t]; omega
  have h := before_large_blocked (t := t) hm (fun j hj _ => hmiss j hj)
    (hN (t+4) (by omega))
  have ht' : t+3=i+1 := by omega
  rw [ht, ht'] at h
  exact h.symm

/-- Unbounded consecutive pairs of prime terms suffice for the permutation conjecture. -/
lemma from_prime_pairs (h : ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ (a i).Prime ∧ (a (i+1)).Prime) :
    Set.BijOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun _ hi => a_pos hi, a_inj, ?_⟩
  intro m hm
  change 0 < m at hm
  by_contra hn
  have hab : ∀ i : ℕ, 1 ≤ i → a i ≠ m := fun i hi he => hn ⟨i, hi, he⟩
  obtain ⟨N, hN⟩ := permanent_block hm hab
  obtain ⟨L, hL⟩ := eventually_large m
  obtain ⟨i, hi, hp, hq⟩ := h (max N L)
  have hNi : N ≤ i := (le_max_left _ _).trans hi
  have hLi : L ≤ i := (le_max_right _ _).trans hi
  have hc {v : ℕ} (hprime : v.Prime) (hmv : m < v) : m.Coprime v :=
    (hprime.coprime_iff_not_dvd.mpr (fun hd => hmv.not_ge (Nat.le_of_dvd hm hd))).symm
  exact (hN i hNi).elim (fun hx => hx (hc hp (hL _ hLi)))
    (fun hx => hx (hc hq (hL _ (by omega))))

lemma prime_precedes_large {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hj : 1 ≤ j) (hbig : p ≤ a j) : ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ a i = p := by
  by_contra! hmiss
  by_cases hs : j ≤ 3
  · have he := seed_le hj hs
    exact hmiss j hj le_rfl (by omega)
  · let t := j-4
    have ht : t+4=j := by dsimp [t]; omega
    have hb := before_large_blocked (t := t) hp.pos (fun i hi hit => hmiss i hi (by omega))
      (show p < a (t+4) by rw [ht]; have := hmiss j hj le_rfl; omega)
    have no_block {k : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) : p.Coprime (a k) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨i, hi, hik, he⟩ := precedence hk hp.pos (Nat.le_of_dvd (a_pos hk) hd)
        (fun q hq hqp => ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one ▸ hd)
      exact hmiss i hi (hik.trans hkj) he
    exact hb.elim (fun hn => hn (no_block (by omega) (by omega)))
      (fun hn => hn (no_block (by omega) (by omega)))

/-- A missing integer excludes its entire arithmetic progression of positive multiples. -/
lemma absent_multiples {m : ℕ} (hm : 0 < m) (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    {j : ℕ} (hj : 1 ≤ j) : ¬m ∣ a j := by
  intro hd
  obtain ⟨i, hi, _, he⟩ := precedence hj hm (Nat.le_of_dvd (a_pos hj) hd)
    (fun _ _ hp => hp.trans hd)
  exact hmiss i hi he

end GreedyHistory

namespace GreedyHistory
open OMA.S_oeis_a352849

/-- Two consecutive primes and their successor give a lower bound for every
number still missing, determined by just three terms. -/
lemma from_one_prime_pair {i m : ℕ} (hi : 2 ≤ i) (hm : 0 < m)
    (hp : (a i).Prime) (hq : (a (i+1)).Prime)
    (h0 : m < a i) (h1 : m < a (i+1)) (h2 : m < a (i+2)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ i+1 ∧ a j = m := by
  by_contra! hmiss
  let t := i-2
  have ht : t+2=i := by dsimp [t]; omega
  have hprev := before_large_blocked (t := t) hm (fun j hj hji => hmiss j hj (by omega))
    (show m < a (t+4) by rwa [show t+4=i+2 by omega])
  have hc {v : ℕ} (hprime : v.Prime) (hv : m < v) : m.Coprime v :=
    (hprime.coprime_iff_not_dvd.mpr (fun hd => hv.not_ge (Nat.le_of_dvd hm hd))).symm
  rw [show t+3=i+1 by omega, ht] at hprev
  exact hprev.elim (fun h => h (hc hq h1)) (fun h => h (hc hp h0))

/-- The permutation conjecture is equivalent to seeing arbitrarily late
adjacent pairs both free of every prime up to an arbitrary threshold. -/
lemma iff_rough_pairs :
    Set.BijOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m} ↔
      ∀ B : ℕ, ∃ i : ℕ, B ≤ i ∧
        ∀ p : ℕ, p.Prime → p ≤ B → ¬p ∣ a i ∧ ¬p ∣ a (i+1) := by
  constructor
  · intro hbij B
    let L := (terms B).sum + B + 10
    let x := B.factorial * L
    have hL : 0 < L := by dsimp [L]; omega
    have hx : 0 < x := Nat.mul_pos (Nat.factorial_pos _) hL
    obtain ⟨j, hj, he⟩ := hbij.2.2 (show x ∈ {m : ℕ | 1 ≤ m} from hx)
    have hjlarge : B+3 < j := by
      by_contra! hj'
      have h := List.le_sum_of_mem (index_mem hj hj')
      have hbound : L ≤ x := by dsimp [x]; nlinarith [Nat.factorial_pos B]
      change a j=x at he
      dsimp [L] at hbound
      omega
    let t := j-4
    have ht : t+4=j := by dsimp [t]; omega
    obtain ⟨hc1, hc2⟩ := coprime_prev t
    rw [ht, he] at hc1 hc2
    refine ⟨t+2, by omega, fun p hp hle => ?_⟩
    have hd : p ∣ x := (Nat.dvd_factorial hp.pos hle).trans (dvd_mul_right _ _)
    constructor
    · exact (hp.coprime_iff_not_dvd).mp (hc2.of_dvd_left hd)
    · exact (hp.coprime_iff_not_dvd).mp (hc1.of_dvd_left hd)
  · intro h
    refine ⟨fun _ hi => a_pos hi, a_inj, ?_⟩
    intro m hm
    change 0 < m at hm
    by_contra hn
    obtain ⟨N, hN⟩ := permanent_block hm (fun i hi he => hn ⟨i, hi, he⟩)
    obtain ⟨i, hi, hrough⟩ := h (max N m)
    rcases hN i ((le_max_left _ _).trans hi) with hb | hb
    · obtain ⟨p, hp, hpm, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
      exact (hrough p hp ((Nat.le_of_dvd hm hpm).trans (le_max_right _ _))).1 hd
    · obtain ⟨p, hp, hpm, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
      exact (hrough p hp ((Nat.le_of_dvd hm hpm).trans (le_max_right _ _))).2 hd
end GreedyHistory

end OMA.R_oeis_a352849_R2
open OMA.R_oeis_a352849_R2.GreedyHistory

theorem OMA.solution : OMA.R_oeis_a352849_R2.H1 := by
  exact ⟨fun _ h => a_pos h, a_inj, fun _ _ hj hm hle hs => precedence hj hm hle hs⟩
