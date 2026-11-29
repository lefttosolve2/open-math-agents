import OMAStatements.S_oeis_a237975

-- Problem: A237975, the least square m^2 among the twin-prime counts twinCount(k n), 1 <= k <= n.
-- Credit: @ReSparkOS
-- The first part of Sun's conjecture says that some k in [1, n] makes twinCount (k n) a square,
-- so the set of admissible m is nonempty, and a nonempty set of naturals has a least element.

theorem OMA.solution : type_of% @OMA.S_oeis_a237975.main := by
  intro h n hn
  have hne : (OMA.S_oeis_a237975.squareMultipliers n).Nonempty :=
    Finset.card_pos.mp (h.1 n hn)
  obtain ⟨k, hk⟩ := hne
  unfold OMA.S_oeis_a237975.squareMultipliers at hk
  rw [Finset.mem_filter] at hk
  obtain ⟨r, hr⟩ := hk.2
  have hc : r ∈ {m | OMA.S_oeis_a237975.candidate n m} := ⟨k, hk.1, by rw [hr]; ring⟩
  exact ⟨sInf {m | OMA.S_oeis_a237975.candidate n m}, Nat.sInf_mem ⟨r, hc⟩,
    fun m hm => Nat.sInf_le hm⟩
