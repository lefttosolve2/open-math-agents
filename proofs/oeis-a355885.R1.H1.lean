import OMAReductions.R_oeis_a355885_R1

open OMA.S_oeis_a355885

theorem OMA.solution : OMA.R_oeis_a355885_R1.H1 := by
  rintro ⟨k,hk⟩
  have hne (n : ℕ) : ({j : ℕ | Good n j} : Set ℕ).Nonempty := ⟨k,hk n⟩
  have hgood (n : ℕ) : Good n (a n) := Nat.sInf_mem (hne n)
  have hmono : Monotone a := by
    intro n m hnm
    apply Nat.sInf_le
    exact ⟨(hgood m).1, fun i hi hin => (hgood m).2 i hi (hin.trans hnm)⟩
  have hb : BddAbove (Set.range a) := ⟨k,by rintro _ ⟨n,rfl⟩; exact Nat.sInf_le (hk n)⟩
  have hm : sSup (Set.range a) ∈ Set.range a := Nat.sSup_mem (Set.range_nonempty a) hb
  obtain ⟨N,hN⟩ := hm
  exact ⟨a N,N,fun n hn => le_antisymm (hN ▸ le_csSup hb (Set.mem_range_self n)) (hmono hn)⟩
