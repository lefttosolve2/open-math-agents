import OMAStatements.S_oeis_a398792

namespace OMA.A398792Proof

open OMA.S_oeis_a398792

theorem oddCount_succ (n r : ℕ) :
    oddCount (n + 1) r = oddCount n r + (if (collatz^[n] r) % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem oddCount_zero (r : ℕ) : oddCount 0 r = 0 := by
  simp [oddCount]

theorem step (n x y : ℕ) (h1 : collatz^[n] x = collatz^[n] y)
    (h2 : oddCount n x = oddCount n y) :
    collatz^[n + 1] x = collatz^[n + 1] y ∧ oddCount (n + 1) x = oddCount (n + 1) y := by
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
  · rw [oddCount_succ, oddCount_succ, h1, h2]

theorem terras (n x : ℕ) : ∀ i, i ≤ n →
    collatz^[i] (x + 2 ^ n) = collatz^[i] x + 3 ^ (oddCount i x) * 2 ^ (n - i) ∧
    oddCount i (x + 2 ^ n) = oddCount i x := by
  intro i
  induction i with
  | zero => intro _; simp [oddCount_zero]
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hk : n - i = (n - (i + 1)) + 1 := by omega
    rw [hk, pow_succ] at h1
    set y := collatz^[i] x with hy
    set M := 3 ^ (oddCount i x) * 2 ^ (n - (i + 1)) with hM
    have h1' : collatz^[i] (x + 2 ^ n) = y + 2 * M := by rw [h1, hM]; ring
    have hpar : (collatz^[i] (x + 2 ^ n)) % 2 = y % 2 := by rw [h1']; omega
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', oddCount_succ,
      oddCount_succ, h2, hpar, h1']
    rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
    · have e1 : collatz (y + 2 * M) = collatz y + M := by
        unfold collatz
        rw [if_pos (by omega), if_pos hy0]; omega
      rw [e1, ← hy, hy0]
      refine ⟨?_, rfl⟩
      rw [if_neg (by omega), hM]; simp
    · have e1 : collatz (y + 2 * M) = collatz y + 3 * M := by
        unfold collatz
        rw [if_neg (by omega), if_neg (by omega)]; omega
      rw [e1, ← hy, hy1]
      refine ⟨?_, rfl⟩
      rw [if_pos rfl, hM, pow_succ]; ring

theorem main_proof : ∀ n : ℕ, 2 * a n ≤ a (n + 1) := by
  intro n
  set P : ℕ → ℕ → Prop := fun m r =>
    (collatz^[m]) r = (collatz^[m]) (r + 1) ∧ oddCount m r = oddCount m (r + 1) with hP
  set S := (Finset.range (2 ^ n)).filter (fun r => P n r) with hS
  set T := (Finset.range (2 ^ (n + 1))).filter (fun r => P (n + 1) r) with hT
  have haS : a n = S.card := rfl
  have haT : a (n + 1) = T.card := rfl
  have hinj : Function.Injective (fun r : ℕ => r + 2 ^ n) := fun u v h => by
    simpa using h
  have hdisj : Disjoint S (S.image (fun r => r + 2 ^ n)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [hS, Finset.mem_filter, Finset.mem_range] at hu
    rw [Finset.mem_image] at hu'
    obtain ⟨v, _, hv⟩ := hu'
    omega
  have hsub : S ∪ S.image (fun r => r + 2 ^ n) ⊆ T := by
    intro u hu
    rw [Finset.mem_union] at hu
    rw [hT, Finset.mem_filter, Finset.mem_range, pow_succ]
    rcases hu with hu | hu
    · rw [hS, Finset.mem_filter, Finset.mem_range] at hu
      obtain ⟨hlt, hp1, hp2⟩ := hu
      exact ⟨by omega, step n u (u + 1) hp1 hp2⟩
    · rw [Finset.mem_image] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      rw [hS, Finset.mem_filter, Finset.mem_range] at hv
      obtain ⟨hlt, hp1, hp2⟩ := hv
      obtain ⟨t1, t2⟩ := terras n v n le_rfl
      obtain ⟨s1, s2⟩ := terras n (v + 1) n le_rfl
      have e : v + 2 ^ n + 1 = v + 1 + 2 ^ n := by ring
      refine ⟨by omega, ?_⟩
      apply step
      · rw [e, t1, s1, hp1, hp2]
      · rw [e, t2, s2, hp2]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj] at hc
  rw [haS, haT]; omega

end OMA.A398792Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a398792.main := OMA.A398792Proof.main_proof
