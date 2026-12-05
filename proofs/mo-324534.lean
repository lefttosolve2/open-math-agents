import OMAStatements.S_mo_324534
import Mathlib

/-!
Let `d = gcd n w ≥ 2` and `h x = 1` if `d ∣ x`, else `0`. The vector `v j = h (j + 1) - h j`
is nonzero (`v 0 = -1`) and depends only on `j mod d`, hence on `j mod n`. Row `i` of the
matrix sums `v` over the window `i, ..., i + w - 1` (mod `n`), which telescopes to
`h (i + w) - h i = 0` since `d ∣ w`. So the determinant over the domain `ℤ` vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hwn hg
  have hn : 0 < n := by omega
  have hdn : Nat.gcd n w ∣ n := Nat.gcd_dvd_left n w
  obtain ⟨m, hm⟩ : Nat.gcd n w ∣ w := Nat.gcd_dvd_right n w
  let h : ℕ → ℤ := fun x => if x % Nat.gcd n w = 0 then 1 else 0
  have hper : ∀ x, h (x % n) = h x := by
    intro x
    simp only [h, Nat.mod_mod_of_dvd x hdn]
  have hper1 : ∀ x, h (x % n + 1) = h (x + 1) := by
    intro x
    have h1 : (x % n + 1) % n = (x + 1) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (x % n + 1) % Nat.gcd n w = (x + 1) % Nat.gcd n w := by
      rw [← Nat.mod_mod_of_dvd (x % n + 1) hdn, h1, Nat.mod_mod_of_dvd _ hdn]
    simp only [h, h2]
  let v : Fin n → ℤ := fun j => h (j.val + 1) - h j.val
  have hv : v ≠ 0 := by
    intro hv0
    have := congrFun hv0 ⟨0, hn⟩
    have h1 : 1 % Nat.gcd n w = 1 := Nat.mod_eq_of_lt hg
    simp [v, h, h1] at this
  apply (Matrix.exists_mulVec_eq_zero_iff).1
  refine ⟨v, hv, ?_⟩
  funext i
  let g : ℕ → Fin n := fun t => ⟨(i.val + t) % n, Nat.mod_lt _ hn⟩
  let S : Finset (Fin n) := (Finset.range w).image g
  have hmem : ∀ j : Fin n, j ∈ S ↔ ∃ t < w, (i.val + t) % n = j.val := by
    intro j
    simp only [S, g, Finset.mem_image, Finset.mem_range, Fin.ext_iff]
  have inj : Set.InjOn g (Finset.range w) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have h3 : (i.val + a) % n = (i.val + b) % n := congrArg Fin.val hab
    have h4 : a % n = b % n := Nat.ModEq.add_left_cancel' i.val h3
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h4
  have key : ∀ t, v (g t) = h (i.val + t + 1) - h (i.val + t) := by
    intro t
    simp only [v, g, hper, hper1]
  show ∑ j, OMA.S_mo_324534.cyclicBand n w i j * v j = 0
  calc ∑ j, OMA.S_mo_324534.cyclicBand n w i j * v j
      = ∑ j, (if j ∈ S then v j else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [OMA.S_mo_324534.cyclicBand, Matrix.of_apply]
        by_cases hj : j ∈ S
        · rw [if_pos hj, if_pos ((hmem j).1 hj), one_mul]
        · rw [if_neg hj, if_neg (fun h' => hj ((hmem j).2 h')), zero_mul]
    _ = ∑ t ∈ Finset.range w, v (g t) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image inj]
    _ = ∑ t ∈ Finset.range w, (h (i.val + (t + 1)) - h (i.val + t)) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [key, add_assoc]
    _ = h (i.val + w) - h (i.val + 0) := Finset.sum_range_sub (fun t => h (i.val + t)) w
    _ = 0 := by
        rw [hm]
        simp only [h, Nat.add_mul_mod_self_left, add_zero, sub_self]
