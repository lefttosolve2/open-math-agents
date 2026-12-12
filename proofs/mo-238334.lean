import OMAStatements.S_mo_238334
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_238334

namespace OMA.P_mo_238334

theorem not_dvd_unit (p : ℕ) (hp : 2 ≤ p) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have hn : p ∣ 1 := by exact_mod_cast h
  have he := Nat.dvd_one.mp hn
  omega

theorem aug (p : ℕ) (s : Polynomial ℤ) (hs : s.coeff 0 = 0) :
    zpRel p (Polynomial.C (p : ℤ) * s) 0 := by
  constructor
  · simp [Polynomial.coeff_C_mul, hs]
  · intro n hn
    simpa [Polynomial.coeff_C_mul] using (dvd_mul_right (p : ℤ) (s.coeff n))

theorem powers (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ¬ zpRel p ((Polynomial.X : Polynomial ℤ) ^ k) 0 := by
  intro h
  cases k with
  | zero => simpa using h.1
  | succ k =>
    apply not_dvd_unit p hp
    simpa using h.2 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

end OMA.P_mo_238334

open OMA.P_mo_238334

theorem OMA.solution : type_of% @OMA.S_mo_238334.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R U V W Z _ _ _ _ _ _ _ _ _ S j i d hi hd hU hZ
    refine ⟨?_, ?_, ?_⟩
    · intro a b h
      rcases h with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      simpa [locMap] using congrArg i ht
    · intro a b h
      rcases h with ⟨t, ht⟩
      have hz : i ((t : R) • ((b.2 : R) • a.1 - (a.2 : R) • b.1)) = 0 := by
        simpa [locMap] using ht
      obtain ⟨u, hu⟩ := (hi _).mp hz
      obtain ⟨s, hs⟩ := hU u
      refine ⟨s * t, ?_⟩
      change ((s : R) * (t : R)) • ((b.2 : R) • a.1 - (a.2 : R) • b.1) = 0
      rw [mul_smul, ← hu, ← j.map_smul, hs, map_zero]
    · intro y
      obtain ⟨s, hs⟩ := hZ (d y.1)
      obtain ⟨x, hx⟩ := (hd ((s : R) • y.1)).mp (by simpa using hs)
      refine ⟨(x, s * y.2), 1, ?_⟩
      change (1 : R) • ((y.2 : R) • i x - ((s : R) * (y.2 : R)) • y.1) = 0
      rw [hx, mul_comm (s : R) (y.2 : R), mul_smul, sub_self, smul_zero]
  · intro p hp
    refine ⟨?_, ?_, aug p Polynomial.X (by simp)⟩
    · intro h
      have hz : (p : ℤ) = 0 := by simpa using h.1
      omega
    · simpa using powers p hp 1
  · intro p hp
    exact ⟨aug p, powers p hp⟩
  · intro R _ p q a b h x y hx hy S hxS hyS
    have hab : (a : R) * (p : R) + (b : R) * (q : R) = 1 := by
      exact_mod_cast congrArg (fun z : ℤ => (z : R)) h
    have hxy : x * y = 0 := by
      calc
        x * y = ((a : R) * (p : R) + (b : R) * (q : R)) * (x * y) := by rw [hab, one_mul]
        _ = (a : R) * y * ((p : R) * x) + (b : R) * x * ((q : R) * y) := by ring
        _ = 0 := by simp [hx, hy]
    obtain ⟨r, hr⟩ := hxS
    obtain ⟨s, hs⟩ := hyS
    have hzero : (0 : R) ∈ S := by
      have he : (r * x) * (s * y) = (r * s) * (x * y) := by ring
      simpa [he, hxy] using S.mul_mem hr hs
    exact ⟨hzero, fun {_} _ _ m => ⟨⟨0, hzero⟩, zero_smul R m⟩⟩
  · intro R _ p u hu x hx S hxS
    have hz : x = 0 := by
      calc
        x = u * (p : R) * x := by rw [hu, one_mul]
        _ = 0 := by rw [mul_assoc, hx, mul_zero]
    obtain ⟨r, hr⟩ := hxS
    have hzero : (0 : R) ∈ S := by simpa [hz] using hr
    exact ⟨hz, hzero, fun {_} _ _ m => ⟨⟨0, hzero⟩, zero_smul R m⟩⟩
