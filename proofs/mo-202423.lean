import OMAStatements.S_mo_202423
import Mathlib
open Polynomial OMA.S_mo_202423

theorem OMA.solution : type_of% @OMA.S_mo_202423.main := by
  intro C
  obtain ⟨m,hm⟩ := exists_nat_gt C
  let n := m+2
  have hn : 1 < n := by dsimp [n]; omega
  let f : ℤ[X] := (X^2+1)^n
  refine ⟨f, ?_, ?_⟩
  · intro x
    dsimp [f]
    rw [eval₂_pow,eval₂_add,eval₂_pow,eval₂_X,eval₂_one]
    exact pow_ne_zero _ (by positivity)
  intro B
  let a := (B+2^n+3).factorial
  have ha0 : 0 < a := Nat.factorial_pos _
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n := a^2+1) (by have := Nat.pow_pos (n:=2) ha0; omega)
  have hpbig : B+2^n+3 < p := by
    by_contra! hh
    have ha : p ∣ a := Nat.dvd_factorial hp.pos hh
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow ha (by decide : 2 ≠ 0))).mpr hd)
  have hB : B < p := lt_of_le_of_lt (by exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hpbig
  have hp2 := hp.two_le
  have hd' : (p : ℤ) ∣ (a : ℤ)^2+1 := by exact_mod_cast hd
  let t : ℤ := (a : ℤ) % p
  have heq : t ≡ (a:ℤ) [ZMOD (p:ℤ)] := by simp [Int.ModEq,t]
  have ht : (p : ℤ) ∣ t^2+1 := Int.modEq_zero_iff_dvd.mp (((heq.pow 2).add (Int.ModEq.refl 1)).trans (Int.modEq_zero_iff_dvd.mpr hd'))
  let P := fun k : ℕ => ∃ s : ℤ, s.natAbs = k ∧ (↑(p^n : ℕ) : ℤ) ∣ f.eval s
  classical
  have htroot : (↑(p^n : ℕ) : ℤ) ∣ f.eval t := by simpa [f] using pow_dvd_pow_of_dvd ht n
  have he : ∃ k, P k := ⟨_,t,rfl,htroot⟩
  obtain ⟨r,hr,hroot⟩ := Nat.find_spec he
  have hmin : ∀ s : ℤ, (↑(p^n : ℕ) : ℤ) ∣ f.eval s → r.natAbs ≤ s.natAbs := fun s hs => hr ▸ Nat.find_min' he (show P s.natAbs from ⟨s,rfl,hs⟩)
  have hpos : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hrle := hmin t htroot
  have ht0 := Int.emod_nonneg (a : ℤ) (ne_of_gt hpos)
  have ht1 := Int.emod_lt_of_pos (a : ℤ) hpos
  have hrs : r.natAbs ≤ p := by dsimp [t] at hrle; omega
  have hpp := Nat.le_self_pow (by omega : n ≠ 0) p
  have hlarge : 1 < r.natAbs := by
    by_contra! hh
    have hh' : r = -1 ∨ r = 0 ∨ r = 1 := by omega
    rcases hh' with e|e|e <;> subst r <;> norm_num [f] at hroot <;> norm_cast at hroot <;> have := Nat.le_of_dvd (by positivity) hroot <;> omega
  refine ⟨p,n,r,hp,hn,hB.trans_le hpp,hroot,hmin,hlarge,?_⟩
  apply le_trans (b := (n:ℝ)) (by dsimp [n]; push_cast; linarith)
  rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast hlarge)),Nat.cast_pow,Real.log_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.log_le_log (by positivity) (by exact_mod_cast hrs)
