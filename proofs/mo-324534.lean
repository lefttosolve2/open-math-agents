import OMAStatements.S_mo_324534
import Mathlib

namespace OMA.P_mo_324534

/-- Indicator of multiples of `d`. -/
def u (d j : ℕ) : ℤ := if j % d = 0 then 1 else 0

lemma u_mod {d n : ℕ} (hdn : d ∣ n) (a : ℕ) : u d (a % n) = u d a := by
  unfold u; rw [Nat.mod_mod_of_dvd a hdn]

lemma u_succ_mod {d n : ℕ} (hdn : d ∣ n) (a : ℕ) : u d (a % n + 1) = u d (a + 1) := by
  unfold u
  rw [Nat.add_mod, Nat.mod_mod_of_dvd a hdn, ← Nat.add_mod]

end OMA.P_mo_324534

open OMA.P_mo_324534 in
theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hwn hg
  set d := Nat.gcd n w with hd
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  have hnpos : 0 < n := by omega
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => u d (j.val + 1) - u d j.val, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, hnpos⟩
    simp only [Pi.zero_apply] at h0
    unfold u at h0
    rw [Nat.mod_eq_of_lt (show 1 < d by omega)] at h0
    simp at h0
  · funext i
    simp only [Matrix.mulVec, dotProduct, OMA.S_mo_324534.cyclicBand, Matrix.of_apply,
      Pi.zero_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have himg : (Finset.univ.filter fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val) =
        (Finset.range w).image (fun t => (⟨(i.val + t) % n, Nat.mod_lt _ hnpos⟩ : Fin n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨t, ht, hj⟩; exact ⟨t, ht, Fin.ext hj⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    rw [himg, Finset.sum_image]
    · simp only [u_mod hdn, u_succ_mod hdn]
      rw [show (fun t => u d (i.val + t + 1) - u d (i.val + t)) =
          (fun t => u d (i.val + (t + 1)) - u d (i.val + t)) from by funext t; rw [add_assoc]]
      rw [Finset.sum_range_sub (fun t => u d (i.val + t)) w]
      simp only [add_zero]
      unfold u
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdw, add_zero, Nat.mod_mod, sub_self]
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have h1 : (i.val + a) % n = (i.val + b) % n := congrArg Fin.val hab
      have h2 : a % n = b % n := Nat.ModEq.add_left_cancel' i.val h1
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
