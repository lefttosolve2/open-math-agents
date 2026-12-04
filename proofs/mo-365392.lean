import OMAStatements.S_mo_365392
import Mathlib

namespace OMA.P_mo_365392

open OMA.S_mo_365392

theorem nthp_ge3 (j : ℕ) : j + 2 + 3 ≤ Nat.nth Nat.Prime (j + 2) := by
  induction j with
  | zero => rw [Nat.nth_prime_two_eq_five]
  | succ j ih =>
    have h : Nat.nth Nat.Prime (j + 2) < Nat.nth Nat.Prime (j + 1 + 2) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (j + 2))
    omega

theorem w_one : gapWeight 1 = 2 := by
  unfold gapWeight
  exact Nat.nth_prime_zero_eq_two

theorem w_ge {k : ℕ} (hk : 1 ≤ k) : k + 1 ≤ gapWeight k := by
  unfold gapWeight
  have h := Nat.add_two_le_nth_prime (k - 1)
  omega

theorem w_ge3 {k : ℕ} (hk : 3 ≤ k) : k + 2 ≤ gapWeight k := by
  unfold gapWeight
  have h := nthp_ge3 (k - 3)
  have e : k - 3 + 2 = k - 1 := by omega
  rw [e] at h
  omega

theorem w_prime (k : ℕ) : (gapWeight k).Prime := by
  unfold gapWeight
  exact Nat.prime_nth_prime _

theorem chain_prime {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) : p.Prime := by
  cases h with
  | single p hp ho => exact hp
  | step hp ho hk he hgap tail => exact hp

theorem chain_sum {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) : s = p + 2 * ks.sum := by
  induction h with
  | single p hp ho => simp
  | step hp ho hk he hgap tail ih =>
    rw [List.sum_cons, ih, he]
    ring

theorem chain_pos {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) : ∀ k ∈ ks, 1 ≤ k := by
  induction h with
  | single p hp ho =>
    intro k hk
    simp at hk
  | step hp ho hk he hgap tail ih =>
    intro k hk'
    rcases List.mem_cons.mp hk' with h' | h'
    · rw [h']
      exact hk
    · exact ih k h'

theorem chain_twin {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) :
    1 ∈ ks → ∃ q, p ≤ q ∧ q.Prime ∧ (q + 2).Prime := by
  induction h with
  | single p hp ho =>
    intro h1
    simp at h1
  | @step p q s k ks hp ho hk he hgap tail ih =>
    intro h1
    rcases List.mem_cons.mp h1 with h' | h'
    · refine ⟨p, le_refl _, hp, ?_⟩
      have hq := chain_prime tail
      rw [he, ← h'] at hq
      exact hq
    · obtain ⟨q', hq, hq1, hq2⟩ := ih h'
      exact ⟨q', by omega, hq1, hq2⟩

theorem K3 (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    2 * (a + (b + c)) + 2 ≤ gapWeight a * (gapWeight b * gapWeight c) := by
  have h1 := w_ge ha
  have h2 := w_ge hb
  have h3 := w_ge hc
  have h4 : (a + 1) * ((b + 1) * (c + 1)) ≤ gapWeight a * (gapWeight b * gapWeight c) :=
    Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
  have h5 : 2 * (a + (b + c)) + 2 ≤ (a + 1) * ((b + 1) * (c + 1)) := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le hc
    nlinarith [Nat.zero_le (a' * b' * c'), Nat.zero_le (a' * b'), Nat.zero_le (a' * c'),
      Nat.zero_le (b' * c')]
  omega

theorem Kstep (k : ℕ) (L : List ℕ) (hk : 1 ≤ k)
    (hQ : 2 * L.sum + 2 ≤ (L.map gapWeight).prod) :
    2 * (k :: L).sum + 2 ≤ ((k :: L).map gapWeight).prod := by
  rw [List.map_cons, List.prod_cons, List.sum_cons]
  have h1 := w_ge hk
  have h2 : (k + 1) * (2 * L.sum + 2) ≤ gapWeight k * (L.map gapWeight).prod :=
    Nat.mul_le_mul h1 hQ
  nlinarith [Nat.zero_le (k * L.sum)]

theorem Klong : ∀ (L : List ℕ), (∀ k ∈ L, 1 ≤ k) → 3 ≤ L.length →
    2 * L.sum + 2 ≤ (L.map gapWeight).prod
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h
  | [a, b, c], hpos, _ => by
    have h := K3 a b c (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
      List.sum_nil, mul_one, add_zero]
    exact h
  | k :: a :: b :: c :: rest, hpos, _ => by
    apply Kstep k _ (hpos k (by simp))
    exact Klong (a :: b :: c :: rest) (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      (by simp)

theorem Kmain : ∀ (ks : List ℕ), (∀ k ∈ ks, 1 ≤ k) →
    (ks.map gapWeight).prod = 2 * ks.sum → 1 ∈ ks ∧ ks.sum ≤ 3
  | [], _, h => by simp at h
  | [a], hpos, h => by
    have ha : 1 ≤ a := hpos a (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
      List.sum_nil, mul_one, add_zero] at h
    have ha1 : a = 1 := by
      by_contra hne
      have h3 := w_ge ha
      have hp := w_prime a
      rcases hp.eq_two_or_odd with h2 | hodd
      · omega
      · omega
    subst ha1
    simp
  | [a, b], hpos, h => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
      List.sum_nil, mul_one, add_zero] at h
    have h1 := w_ge ha
    have h2 := w_ge hb
    have h3 : (a + 1) * (b + 1) ≤ gapWeight a * gapWeight b := Nat.mul_le_mul h1 h2
    have hab : a = 1 ∨ b = 1 := by
      by_contra hne
      obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
      obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ b by omega)
      subst ha'
      subst hb'
      nlinarith [Nat.zero_le (a' * b')]
    rcases hab with hab | hab
    · subst hab
      rw [w_one] at h
      have hb2 : b ≤ 2 := by
        by_contra hgt
        have h4 := w_ge3 (k := b) (by omega)
        omega
      refine ⟨by simp, ?_⟩
      simp only [List.sum_cons, List.sum_nil]
      omega
    · subst hab
      rw [w_one] at h
      have ha2 : a ≤ 2 := by
        by_contra hgt
        have h4 := w_ge3 (k := a) (by omega)
        omega
      refine ⟨by simp, ?_⟩
      simp only [List.sum_cons, List.sum_nil]
      omega
  | a :: b :: c :: rest, hpos, h => by
    have h' := Klong (a :: b :: c :: rest) hpos (by simp)
    omega

end OMA.P_mo_365392

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  constructor
  · intro H N
    obtain ⟨n, hn, h4, hnp, r, ks, hleast, hchain, hprod⟩ := H (N + 3)
    have hmem : OMA.S_mo_365392.GoldbachRadius n r := hleast.1
    obtain ⟨hr0, hpm, hpp⟩ := hmem
    have h2 := hpm.two_le
    have hsum := OMA.P_mo_365392.chain_sum hchain
    have hr : r = ks.sum := by omega
    obtain ⟨hK1, hK2⟩ := OMA.P_mo_365392.Kmain ks (OMA.P_mo_365392.chain_pos hchain)
      (by rw [hprod, hr])
    obtain ⟨q, hq, hq1, hq2⟩ := OMA.P_mo_365392.chain_twin hchain hK1
    exact ⟨q, by omega, hq1, hq2⟩
  · intro H N
    obtain ⟨p, hp, hp1, hp2⟩ := H (N + 3)
    have hodd : p % 2 = 1 := by
      rcases hp1.eq_two_or_odd with h | h
      · omega
      · exact h
    have hnp : ¬ (p + 1).Prime := by
      intro hpr
      rcases hpr.eq_two_or_odd with h | h <;> omega
    have e1 : p + 1 - 1 = p := by omega
    have e2 : p + 1 + 1 = p + 2 := by omega
    refine ⟨p + 1, by omega, by omega, hnp, 1, [1], ⟨⟨Nat.one_pos, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [e1]
      exact hp1
    · exact hp2
    · intro s hs
      have hs' : OMA.S_mo_365392.GoldbachRadius (p + 1) s := hs
      have hs0 := hs'.1
      omega
    · rw [e1, e2]
      refine OMA.S_mo_365392.GapChain.step (q := p + 2) hp1 (by omega) Nat.one_pos rfl ?_
        (OMA.S_mo_365392.GapChain.single (p + 2) hp2 (by omega))
      intro j hj1 hj2
      have hj : j = p + 1 := by omega
      rw [hj]
      exact hnp
    · simp [OMA.P_mo_365392.w_one]
