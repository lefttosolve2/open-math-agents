import OMAStatements.S_mo_475414
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_475414.main := by
  intro F L G U _ _ _ _ v w N r res frob f hf hv hw hr hker ho hn hres
  have h (x) : res (r x) = 1 ↔ (f : ℤ) ∣ (v x).toAdd := by rw [hres, ← ho, orderOf_dvd_iff_zpow_eq_one]
  have hs (x) (hx : v x = 1) : res (r x) = 1 := by simp [hres, hx]
  refine ⟨Set.ext fun g => ⟨?_, fun hg => ?_⟩, Set.ext h, hs, fun e => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hs x hx
  · obtain ⟨x, rfl⟩ := hr g
    obtain ⟨k, hk⟩ := (h x).1 hg
    obtain ⟨y, hy⟩ := hw (.ofAdd k)
    have : r (N y) = 1 := MonoidHom.mem_ker.1 (hker ▸ ⟨y, rfl⟩)
    have : v (N y) = v x := Multiplicative.toAdd.injective (by simp [hn, hy, hk])
    exact ⟨x / N y, by simp [*], by simp [*]⟩
  · obtain ⟨x, hx⟩ := hv (.ofAdd f)
    have : v x = 1 := e ((h x).2 (by simp [hx]))
    simp [hx] at this
    omega
