import OMAStatements.S_oeis_a279419

theorem OMA.solution : type_of% @OMA.S_oeis_a279419.main := by
  have pm {p : ℕ} (q : ℕ) (hp : p.Prime) (hq : 1 < q) (h : q ∣ p) : p = q :=
    ((Nat.dvd_prime hp).mp h).resolve_left (by omega) |>.symm
  refine Set.infinite_of_forall_exists_gt fun N => ⟨2310 * N + 478, ⟨⟨⟨1155 * N + 239, by omega⟩, ?_⟩,
    Or.inr ⟨⟨1155 * N + 239, by omega⟩, ?_⟩⟩, by omega⟩ <;> rintro ⟨p, -, hp, hm, ha⟩ <;>
    have := pm 3 hp (by omega) <;> have := pm 3 hm (by omega) <;> have := pm 3 ha (by omega) <;>
    have := pm 5 hp (by omega) <;> have := pm 5 hm (by omega) <;> have := pm 7 hp (by omega) <;>
    have := pm 11 hm (by omega) <;> rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h <;> omega
