import OMAStatements.S_oeis_a398792
import Mathlib

open OMA.S_oeis_a398792

theorem OMA.a398792_oc_succ (i z : ℕ) :
    oddCount (i + 1) z = oddCount i z + (if (collatz^[i]) z % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => by simp at hm)]
  · rfl

/-- Terras: adding `2^n m` shifts the first `n` iterates by `3^(odd count) 2^(n-i) m`
and leaves the parities unchanged. -/
theorem OMA.a398792_terras (n m x : ℕ) : ∀ i ≤ n,
    (collatz^[i]) (x + 2 ^ n * m) = (collatz^[i]) x + 3 ^ (oddCount i x) * 2 ^ (n - i) * m ∧
      oddCount i (x + 2 ^ n * m) = oddCount i x := by
  intro i
  induction i with
  | zero => intro _; simp [oddCount]
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    set y := (collatz^[i]) x with hy
    set c := oddCount i x with hc
    have hT : 2 ^ (n - i) = 2 * 2 ^ (n - (i + 1)) := by
      rw [← pow_succ']; congr 1; omega
    set K := 3 ^ c * 2 ^ (n - (i + 1)) * m with hK
    have hY : (collatz^[i]) (x + 2 ^ n * m) = y + 2 * K := by rw [h1, hT, hK]; ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', OMA.a398792_oc_succ,
      OMA.a398792_oc_succ, hY, h2, ← hy, ← hc]
    unfold collatz
    rcases Nat.even_or_odd' y with ⟨q, hq | hq⟩
    · have e1 : (y + 2 * K) % 2 = 0 := by omega
      have e2 : y % 2 = 0 := by omega
      rw [if_pos e1, if_pos e2, if_neg (by omega), if_neg (by omega)]
      refine ⟨?_, rfl⟩
      rw [add_zero, ← hK]
      omega
    · have e1 : ¬ (y + 2 * K) % 2 = 0 := by omega
      have e2 : ¬ y % 2 = 0 := by omega
      rw [if_neg e1, if_neg e2, if_pos (by omega), if_pos (by omega)]
      refine ⟨?_, rfl⟩
      have : 3 ^ (c + 1) * 2 ^ (n - (i + 1)) * m = 3 * K := by rw [hK]; ring
      rw [this]
      omega

def OMA.a398792_P (n r : ℕ) : Prop :=
  (collatz^[n]) r = (collatz^[n]) (r + 1) ∧ oddCount n r = oddCount n (r + 1)

theorem OMA.a398792_ext (n r : ℕ) (h : OMA.a398792_P n r) : OMA.a398792_P (n + 1) r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
  · rw [OMA.a398792_oc_succ, OMA.a398792_oc_succ, h1, h2]

theorem OMA.a398792_shift (n r : ℕ) (h : OMA.a398792_P n r) : OMA.a398792_P n (r + 2 ^ n) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a1, a2⟩ := OMA.a398792_terras n 1 r n le_rfl
  obtain ⟨b1, b2⟩ := OMA.a398792_terras n 1 (r + 1) n le_rfl
  rw [mul_one] at a1 a2 b1 b2
  rw [show r + 1 + 2 ^ n = r + 2 ^ n + 1 by ring] at b1 b2
  exact ⟨by rw [a1, b1, h1, h2], by rw [a2, b2, h2]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a398792.main := by
  intro n
  unfold a
  set S := (Finset.range (2 ^ n)).filter (fun r =>
    (collatz^[n]) r = (collatz^[n]) (r + 1) ∧ oddCount n r = oddCount n (r + 1)) with hS
  set T := (Finset.range (2 ^ (n + 1))).filter (fun r =>
    (collatz^[n + 1]) r = (collatz^[n + 1]) (r + 1) ∧
      oddCount (n + 1) r = oddCount (n + 1) (r + 1)) with hT
  have hdisj : Disjoint S (S.map ⟨fun r => r + 2 ^ n, add_left_injective _⟩) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    obtain ⟨s, hs, hsr⟩ := Finset.mem_map.mp h2
    simp only [Function.Embedding.coeFn_mk] at hsr
    have := (Finset.mem_range.mp (Finset.mem_filter.mp h1).1)
    omega
  have hsub : S ∪ S.map ⟨fun r => r + 2 ^ n, add_left_injective _⟩ ⊆ T := by
    intro r hr
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp h
      have := Finset.mem_range.mp hr1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), OMA.a398792_ext n r hr2⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
      have := Finset.mem_range.mp hs1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp only [Function.Embedding.coeFn_mk]; omega),
        OMA.a398792_ext n _ (OMA.a398792_shift n s hs2)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at this
  omega
