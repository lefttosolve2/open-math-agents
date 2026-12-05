import OMAStatements.S_oeis_a131391

open OMA.S_oeis_a131391

private theorem enumerated {p : ℕ → Prop} (hp : (Set.ofPred p).Infinite) (m : ℕ) :
    (∃ n : ℕ, 1 ≤ n ∧ Nat.nth p (n - 1) = m) ↔ p m := by
  classical
  constructor
  · rintro ⟨n, _, rfl⟩
    exact Nat.nth_mem _ (fun hf => (hp hf).elim)
  · intro hm
    exact ⟨Nat.count p m + 1, by omega, by simpa using Nat.nth_count hm⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a131391.main := by
  intro h m hm
  have index_infinite (s : Set ℤ) (hs : s.Infinite) :
      ({i : ℕ | d (i+1) ∈ s} : Set ℕ).Infinite := by
    apply hs.preimage (f := fun i : ℕ => d (i+1))
    intro z _
    obtain ⟨n, hn, he⟩ := (h z).exists
    exact ⟨n-1, by simpa [Nat.sub_add_cancel hn] using he⟩
  have hpos : (Set.ofPred fun i : ℕ => 0 < d (i+1)).Infinite :=
    index_infinite (Set.Ioi 0) (Set.Ioi_infinite 0)
  have hneg : (Set.ofPred fun i : ℕ => d (i+1) < 0).Infinite :=
    index_infinite (Set.Iio 0) (Set.Iio_infinite 0)
  unfold A131391 A131392
  rw [enumerated hpos, enumerated hneg]
  have hne : d (m+1) ≠ 0 := by
    intro he
    have hz : 1 ≤ (1 : ℕ) ∧ d 1 = 0 := ⟨by decide, rfl⟩
    have heq := (h 0).unique ⟨by omega, he⟩ hz
    omega
  omega
