import OMAStatements.S_mo_365392
import Mathlib

namespace OMA.W251A

open OMA.S_mo_365392

lemma nth_mono_lt (a b : ℕ) (h : a < b) : Nat.nth Nat.Prime a < Nat.nth Nat.Prime b :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime h

lemma nth_ge3 (j : ℕ) (hj : 2 ≤ j) : j + 3 ≤ Nat.nth Nat.Prime j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge j 2 with h | h
    · have : j = 1 := by omega
      subst this
      rw [Nat.nth_prime_two_eq_five]
    · have := ih h
      have := nth_mono_lt j (j+1) (by omega)
      omega

lemma gw_ge (k : ℕ) (hk : 0 < k) : k + 1 ≤ gapWeight k := by
  unfold gapWeight
  have := Nat.add_two_le_nth_prime (k - 1)
  omega

lemma gw_ge3 (k : ℕ) (hk : 3 ≤ k) : k + 2 ≤ gapWeight k := by
  unfold gapWeight
  have := nth_ge3 (k - 1) (by omega)
  omega

lemma gw_one : gapWeight 1 = 2 := by
  unfold gapWeight; simpa using Nat.nth_prime_zero_eq_two

lemma gw_odd (k : ℕ) (hk : 2 ≤ k) : Odd (gapWeight k) := by
  unfold gapWeight
  apply (Nat.prime_nth_prime (k-1)).odd_of_ne_two
  have := nth_mono_lt 0 (k-1) (by omega)
  rw [Nat.nth_prime_zero_eq_two] at this
  omega

lemma chain_start {p s L} (h : GapChain p s L) : p.Prime ∧ 3 ≤ p := by
  cases h with
  | single p hp ho => exact ⟨hp, ho⟩
  | step hp ho _ _ _ _ => exact ⟨hp, ho⟩

lemma chain_sum {p s L} (h : GapChain p s L) : s = p + 2 * L.sum ∧ ∀ k ∈ L, 0 < k := by
  induction h with
  | single p hp ho => simp
  | step hp ho hk he hgap tail ih =>
    refine ⟨?_, ?_⟩
    · rw [ih.1, he]; simp; ring
    · intro k hk'
      simp at hk'
      rcases hk' with h | h
      · omega
      · exact ih.2 k h

lemma chain_twin {p s L} (h : GapChain p s L) (h1 : 1 ∈ L) :
    ∃ q ≥ p, q.Prime ∧ (q + 2).Prime := by
  induction h with
  | single p hp ho => simp at h1
  | step hp ho hk he hgap tail ih =>
    rename_i p' q' s' k' ks'
    simp at h1
    rcases h1 with h | h
    · subst h
      refine ⟨p', le_refl _, hp, ?_⟩
      have := (chain_start tail).1
      rw [he] at this; simpa using this
    · obtain ⟨q, hq, h2⟩ := ih h
      exact ⟨q, by omega, h2⟩

lemma prod_odd (L : List ℕ) (h : ∀ k ∈ L, 2 ≤ k) : Odd (L.map gapWeight).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (gw_odd a (h a (by simp))).mul (ih (fun k hk => h k (by simp [hk])))

lemma prod_ge (L : List ℕ) (h : ∀ k ∈ L, 0 < k) : 1 + L.sum ≤ (L.map gapWeight).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h1 := ih (fun k hk => h k (by simp [hk]))
    have h2 := gw_ge a (h a (by simp))
    have h3 := Nat.mul_le_mul h2 h1
    have h4 : 1 + (a + t.sum) ≤ (a + 1) * (1 + t.sum) := by ring_nf; omega
    omega

lemma key (L : List ℕ) (h : ∀ k ∈ L, 0 < k) (he : (L.map gapWeight).prod = 2 * L.sum) :
    1 ∈ L ∧ L.sum ≤ 3 := by
  have h1 : 1 ∈ L := by
    by_contra hn
    have := prod_odd L (fun k hk => by
      have := h k hk
      have : k ≠ 1 := fun e => hn (e ▸ hk)
      omega)
    rw [he] at this
    exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) this
  refine ⟨h1, ?_⟩
  have hp := List.perm_cons_erase h1
  have hs := hp.sum_eq
  have hpr := (hp.map gapWeight).prod_eq
  rw [hs] at he; rw [hpr] at he
  rw [hs]
  set R := L.erase 1 with hR
  have hRpos : ∀ k ∈ R, 0 < k := fun k hk => h k (List.mem_of_mem_erase hk)
  simp only [List.map_cons, List.prod_cons, List.sum_cons, gw_one] at he ⊢
  have he' : (R.map gapWeight).prod = 1 + R.sum := by omega
  match R, hRpos, he' with
  | [], _, _ => simp
  | [b], hb, hh =>
    simp at hh ⊢
    have hb0 := hb b (by simp)
    by_contra hc
    have := gw_ge3 b (by omega)
    omega
  | a :: b :: T, hab, hh =>
    exfalso
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hh
    have hT := prod_ge T (fun k hk => hab k (by simp [hk]))
    have ha := gw_ge a (hab a (by simp))
    have hb := gw_ge b (hab b (by simp))
    have ha0 := hab a (by simp)
    have hb0 := hab b (by simp)
    have h3 := Nat.mul_le_mul ha (Nat.mul_le_mul hb hT)
    have h5 : 1 ≤ a * b := Nat.mul_le_mul ha0 hb0
    have h6 : (a + 1) * ((b + 1) * (1 + T.sum)) = 1 + a + b + T.sum + a * b + a * T.sum + b * T.sum + a * b * T.sum := by ring
    omega

lemma nps (p : ℕ) (hpp : p.Prime) (h3 : 3 ≤ p) : ¬ (p + 1).Prime := by
  intro hc
  rcases hpp.eq_two_or_odd' with e | e
  · omega
  · rcases hc.eq_two_or_odd' with e' | e'
    · omega
    · obtain ⟨a, ha⟩ := e; obtain ⟨b, hb⟩ := e'; omega

end OMA.W251A

open OMA.S_mo_365392 in
theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  constructor
  · intro h N
    obtain ⟨n, hn, h4, hnp, r, L, hleast, hchain, hprod⟩ := h (N + 3)
    have hr := hleast.1.1
    obtain ⟨hs, hpos⟩ := OMA.W251A.chain_sum hchain
    obtain ⟨hpr, h3⟩ := OMA.W251A.chain_start hchain
    have hrn : r < n := by
      by_contra hc
      have : n - r = 0 := by omega
      omega
    have hrs : r = L.sum := by omega
    have hk := OMA.W251A.key L hpos (by rw [hprod, hrs])
    obtain ⟨q, hq, h2⟩ := OMA.W251A.chain_twin hchain hk.1
    exact ⟨q, by omega, h2⟩
  · intro h N
    obtain ⟨p, hp, hpp, hp2⟩ := h (N + 3)
    refine ⟨p + 1, by omega, by omega, ?_, 1, [1], ?_, ?_, ?_⟩
    · exact OMA.W251A.nps p hpp (by omega)
    · refine ⟨⟨by omega, by simpa using hpp, by simpa using hp2⟩, ?_⟩
      intro s hs
      exact hs.1
    · simp only [Nat.add_sub_cancel]
      refine GapChain.step hpp (by omega) (by omega) (by ring) ?_ (GapChain.single _ (by simpa [add_assoc] using hp2) (by omega))
      intro j h1 h2
      have : j = p + 1 := by omega
      subst this
      exact OMA.W251A.nps p hpp (by omega)
    · simp [OMA.W251A.gw_one]
