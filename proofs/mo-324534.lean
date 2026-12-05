import OMAStatements.S_mo_324534
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hwn hg
  have hdn : Nat.gcd n w ∣ n := Nat.gcd_dvd_left n w
  have hdw : Nat.gcd n w ∣ w := Nat.gcd_dvd_right n w
  generalize Nat.gcd n w = d at hg hdn hdw
  have hn : 0 < n := by omega
  let u : ℕ → ℤ := fun s => (if d ∣ s + 1 then 1 else 0) - (if d ∣ s then 1 else 0)
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => u j.val, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, hn⟩
    have h1 : ¬ d ∣ 0 + 1 := by
      intro hd1
      have := Nat.le_of_dvd (by norm_num) hd1
      omega
    simp [u, h1] at h0
  · funext i
    have hu : ∀ t, u ((i.val + t) % n) =
        (if d ∣ i.val + (t + 1) then (1 : ℤ) else 0) - (if d ∣ i.val + t then 1 else 0) := by
      intro t
      have e1 : d ∣ (i.val + t) % n ↔ d ∣ i.val + t := Nat.dvd_mod_iff hdn
      have e2 : d ∣ (i.val + t) % n + 1 ↔ d ∣ i.val + (t + 1) := by
        have hx : i.val + (t + 1) = n * ((i.val + t) / n) + ((i.val + t) % n + 1) := by
          have := Nat.div_add_mod (i.val + t) n
          omega
        rw [hx]
        exact (Nat.dvd_add_right (Dvd.dvd.mul_right hdn _)).symm
      simp only [u, e1, e2]
    have hinj : Set.InjOn (fun t => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)) (range w) := by
      intro t ht t' ht' h
      simp only [Fin.mk.injEq] at h
      have ht := Finset.mem_range.mp (Finset.mem_coe.mp ht)
      have ht' := Finset.mem_range.mp (Finset.mem_coe.mp ht')
      have h2 : t ≡ t' [MOD n] := Nat.ModEq.add_left_cancel' i.val h
      exact Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
    have hsum : (OMA.S_mo_324534.cyclicBand n w).mulVec (fun j => u j.val) i =
        ∑ t ∈ range w, u ((i.val + t) % n) := by
      simp only [Matrix.mulVec, dotProduct, OMA.S_mo_324534.cyclicBand, Matrix.of_apply, ite_mul,
        one_mul, zero_mul]
      refine (Finset.sum_congr rfl fun j _ => if_congr
        (show (∃ t < w, (i.val + t) % n = j.val) ↔
          j ∈ (range w).image (fun t => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)) from ?_)
        rfl rfl).trans ?_
      · simp [Fin.ext_iff]
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image hinj]
    rw [hsum]
    simp only [hu]
    rw [Finset.sum_range_sub (fun t => if d ∣ i.val + t then (1 : ℤ) else 0)]
    have e3 : d ∣ i.val + w ↔ d ∣ i.val + 0 := by
      rw [add_zero]
      exact Nat.dvd_add_left hdw
    simp [e3]
