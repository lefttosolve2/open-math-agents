import OMAReductions.R_oeis_a339624_R1

open OMA.S_oeis_a339624

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a339624_R1.H1 := by
  have finiteCheck : ∀ (n : Fin 24) (k : Fin 8),
      (Nat.digits 10 ((n.val + 2) ^ (k.val + 5))).reverse ≠
        Nat.digits 10 ((n.val + 2) ^ (k.val + 5)) := by decide
  intro n hn k hk
  obtain ⟨hnLo, hnHi⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hkLo, hkHi⟩ := Finset.mem_Icc.mp hk
  have h := finiteCheck ⟨n - 2, by omega⟩ ⟨k - 5, by omega⟩
  change (Nat.digits 10 ((n - 2 + 2) ^ (k - 5 + 5))).reverse ≠
    Nat.digits 10 ((n - 2 + 2) ^ (k - 5 + 5)) at h
  unfold Pal
  rwa [Nat.sub_add_cancel hnLo, Nat.sub_add_cancel hkLo] at h
