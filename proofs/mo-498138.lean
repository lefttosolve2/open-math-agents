import OMAStatements.S_mo_498138
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_498138.main := ⟨fun h x => by
  obtain ⟨y, hy⟩ := h (x+1)
  refine ⟨x+1+y, by omega, by_contra fun hp => ?_⟩
  obtain ⟨a, ⟨b, e⟩, ha, hl⟩ := Nat.exists_dvd_of_not_prime2 (by nlinarith) hp
  rcases b with _ | _ | b
  · simp_all
  · simp_all
  · exact hy (a-2) b (by rw [e, Nat.sub_add_cancel ha])
, fun h x => by
  obtain ⟨n, hn, hp⟩ := h x
  refine ⟨n - x, fun u v e => ?_⟩
  rw [Nat.add_sub_of_le hn] at e
  rw [e] at hp
  exact Nat.not_prime_mul (by omega) (by omega) hp⟩
