import OMAStatements.S_mo_340082
import Mathlib

namespace OMA

def sh (p k : ℕ) : ℕ :=
  if p % 2 = 1 then k else if 2 * k < p then k else if k + 1 < p then k + 1 else p / 2

lemma mod_cases (x p : ℕ) (hx : x < 2 * p) : x % p = if x < p then x else x - p := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma key (p a b c : ℕ) (ha : a < p) (hb : b < p) (hc : c < p)
    (h : (a + c) % p = (b + c) % p) : a = b := by
  rw [mod_cases (a + c) p (by omega), mod_cases (b + c) p (by omega)] at h
  split_ifs at h <;> omega

lemma sh_lt (p k : ℕ) (hk : k < p) : sh p k < p := by
  unfold sh
  split_ifs <;> omega

lemma sh_inj (p k l : ℕ) (hk : k < p) (hl : l < p) (h : sh p k = sh p l) : k = l := by
  unfold sh at h
  split_ifs at h <;> omega

lemma diag_inj (p k l : ℕ) (hk : k + 1 < p) (hl : l + 1 < p)
    (h : (k + sh p k) % p = (l + sh p l) % p) : k = l := by
  have h1 := sh_lt p k (by omega)
  have h2 := sh_lt p l (by omega)
  rw [mod_cases (k + sh p k) p (by omega), mod_cases (l + sh p l) p (by omega)] at h
  unfold sh at h
  split_ifs at h <;> omega

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p hm hn hmn hp
  have hmp : m ≤ p := le_trans (le_max_left m n) hp
  have hnp : n ≤ p := le_trans (le_max_right m n) hp
  have hp0 : 0 < p := by omega
  refine ⟨fun i j => ⟨(j.val + sh p i.val) % p, Nat.mod_lt _ hp0⟩, ?_, ?_, ?_⟩
  · intro i a b hab
    have h : (a.val + sh p i.val) % p = (b.val + sh p i.val) % p := congrArg Fin.val hab
    exact Fin.ext (key p a.val b.val (sh p i.val) (lt_of_lt_of_le a.2 hnp)
      (lt_of_lt_of_le b.2 hnp) (sh_lt p i.val (lt_of_lt_of_le i.2 hmp)) h)
  · intro j a b hab
    have h : (j.val + sh p a.val) % p = (j.val + sh p b.val) % p := congrArg Fin.val hab
    rw [add_comm j.val, add_comm j.val] at h
    have h2 := key p (sh p a.val) (sh p b.val) j.val (sh_lt p a.val (lt_of_lt_of_le a.2 hmp))
      (sh_lt p b.val (lt_of_lt_of_le b.2 hmp)) (lt_of_lt_of_le j.2 hnp) h
    exact Fin.ext (sh_inj p a.val b.val (lt_of_lt_of_le a.2 hmp) (lt_of_lt_of_le b.2 hmp) h2)
  · intro a b hab
    have h : (a.val + sh p a.val) % p = (b.val + sh p b.val) % p := congrArg Fin.val hab
    have ha := lt_min_iff.mp a.2
    have hb := lt_min_iff.mp b.2
    exact Fin.ext (diag_inj p a.val b.val (by omega) (by omega) h)
