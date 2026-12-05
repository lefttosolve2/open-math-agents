import OMAStatements.S_oeis_a350542
import Mathlib

open OMA.S_oeis_a350542

lemma prime_not_mod (p k : Nat) (hp : p.Prime) (hk : 1 < k) (hkp : k < p) : Not (p % k = 0) := by
  intro h
  have hd : Dvd.dvd k p := Nat.dvd_of_mod_eq_zero h
  rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega

lemma twin_residues (m : Nat) (hm : 6 < m) (ht : Twin m) :
    m % 6 = 0 /\ Not (m % 5 = 1) /\ Not (m % 5 = 4) := by
  have h1 := ht.1
  have h2 := ht.2
  have h12 := prime_not_mod (m - 1) 2 h1 (by omega) (by omega)
  have h13 := prime_not_mod (m - 1) 3 h1 (by omega) (by omega)
  have h23 := prime_not_mod (m + 1) 3 h2 (by omega) (by omega)
  have h15 := prime_not_mod (m - 1) 5 h1 (by omega) (by omega)
  have h25 := prime_not_mod (m + 1) 5 h2 (by omega) (by omega)
  generalize he : m % 30 = r
  have hr : r < 30 := by omega
  interval_cases r <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a350542.main := by
  constructor
  case left =>
    intro x y z w hx hs
    have tx := hs.1
    have ty := hs.2.1
    have tz := hs.2.2.1
    have tw := hs.2.2.2.1
    have hxy := hs.2.2.2.2.1
    have hyz := hs.2.2.2.2.2.1
    have hzw := hs.2.2.2.2.2.2.1
    have rx := twin_residues x hx tx
    have ry := twin_residues y (by omega) ty
    have rz := twin_residues z (by omega) tz
    have rw := twin_residues w (by omega) tw
    by_contra hn
    have hy : y = x + 6 \/ y = x + 12 := by omega
    have hz : z = y + 6 \/ z = y + 12 := by omega
    have hw : w = z + 6 \/ w = z + 12 := by omega
    rcases hy with hy | hy <;> rcases hz with hz | hz <;> rcases hw with hw | hw
    all_goals generalize he : x % 30 = r
    all_goals have hr : r < 30 := by omega
    all_goals interval_cases r <;> omega
  case right =>
    refine Exists.intro 12 (Exists.intro 18 (Exists.intro 30 (Exists.intro 42 ?_)))
    unfold Successive Twin
    decide




