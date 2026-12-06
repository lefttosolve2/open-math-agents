import OMAStatements.S_mo_393975
import Mathlib

open OMA.S_mo_393975 in
theorem OMA.solution : type_of% @OMA.S_mo_393975.main := by
  classical
  intro n _hn
  let total : M n → ℕ := fun x => ∑ i : Fin (n - 1), x i
  have inS_iff_dvd (x : M n) : InS n x ↔ n ∣ weightSum n x := by
    exact Nat.modEq_zero_iff_dvd
  have weightSum_add (y z : M n) :
      weightSum n (y + z) = weightSum n y + weightSum n z := by
    simp only [weightSum, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]
  have subS {x y : M n} (hx : InS n x) (hy : InS n y) (hle : y ≤ x) :
      InS n (x - y) := by
    have hxy : x = y + (x - y) := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      exact (Nat.add_sub_of_le (hle i)).symm
    have hsum : weightSum n x = weightSum n y + weightSum n (x - y) := by
      calc
        weightSum n x = weightSum n (y + (x - y)) := congrArg (weightSum n) hxy
        _ = weightSum n y + weightSum n (x - y) := weightSum_add _ _
    have hx' : n ∣ weightSum n x := (inS_iff_dvd x).1 hx
    have hy' : n ∣ weightSum n y := (inS_iff_dvd y).1 hy
    apply (inS_iff_dvd (x - y)).2
    rw [hsum] at hx'
    have h := Nat.dvd_sub hx' hy'
    simpa using h
  have total_add (y z : M n) : total (y + z) = total y + total z := by
    simp [total, Finset.sum_add_distrib]
  have total_pos {z : M n} (hz : z ≠ 0) : 0 < total z := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have hi' : z i ≠ 0 := by simpa using hi
    change 0 < ∑ j : Fin (n - 1), z j
    exact Finset.sum_pos' (fun j _ => Nat.zero_le (z j))
      ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero hi'⟩
  have gen_aux : ∀ k : ℕ, ∀ x : M n, total x = k → InS n x →
      ∃ l : List (M n), (∀ y ∈ l, Irred n y) ∧ l.sum = x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hxk hxS
      by_cases hx0 : x = 0
      · subst x
        exact ⟨[], by simp, by simp⟩
      by_cases hxIrr : Irred n x
      · exact ⟨[x], by simp [hxIrr], by simp⟩
      · have hnot : ¬ (∀ y z : M n, InS n y → InS n z → x = y + z →
            y = 0 ∨ z = 0) := by
          intro hdecomp
          exact hxIrr ⟨hxS, hx0, hdecomp⟩
        push_neg at hnot
        obtain ⟨y, z, hyS, hzS, hxyz, hy0, hz0⟩ := hnot
        have hsum : total x = total y + total z := by
          calc
            total x = total (y + z) := congrArg total hxyz
            _ = total y + total z := total_add y z
        have hy_lt : total y < k := by
          have hpos : 0 < total z := total_pos hz0
          omega
        have hz_lt : total z < k := by
          have hpos : 0 < total y := total_pos hy0
          omega
        obtain ⟨ly, hly, hlysum⟩ := ih (total y) hy_lt y rfl hyS
        obtain ⟨lz, hlz, hlzsum⟩ := ih (total z) hz_lt z rfl hzS
        refine ⟨ly ++ lz, ?_, ?_⟩
        · intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · exact hly w hw
          · exact hlz w hw
        · simp only [List.sum_append, hlysum, hlzsum]
          exact hxyz.symm
  have irred_min : ∀ x : M n, Irred n x ↔ MinimalZeroSum n x := by
    intro x
    constructor
    · rintro ⟨hxS, hx0, hx⟩
      refine ⟨hxS, hx0, ?_⟩
      intro y hyS hy0 hyx hyle
      have hsub : InS n (x - y) := subS hxS hyS hyle
      have hxy : x = y + (x - y) := by
        funext i
        simp only [Pi.add_apply, Pi.sub_apply]
        exact (Nat.add_sub_of_le (hyle i)).symm
      rcases hx y (x - y) hyS hsub hxy with hyzero | hsubzero
      · exact hy0 hyzero
      · rw [hsubzero, add_zero] at hxy
        exact hyx hxy.symm
    · rintro ⟨hxS, hx0, hmin⟩
      refine ⟨hxS, hx0, ?_⟩
      intro y z hyS hzS hxyz
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      by_cases hz0 : z = 0
      · exact Or.inr hz0
      exfalso
      have hyle : y ≤ x := by
        rw [hxyz]
        intro i
        simp only [Pi.add_apply]
        omega
      have hyx : y ≠ x := by
        intro hyx
        apply hz0
        funext i
        have hi := congrFun hxyz i
        have hji := congrFun hyx i
        simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
        omega
      exact hmin y hyS hy0 hyx hyle
  have coord_bound : ∀ x : M n, Irred n x → ∀ i, x i ≤ n := by
    intro x hxIrr i
    have hxMin : MinimalZeroSum n x := (irred_min x).1 hxIrr
    by_contra hxi
    have hnx : n < x i := by omega
    let y : M n := fun j => if j = i then n else 0
    have hws : weightSum n y = (i.val + 1) * n := by
      unfold weightSum
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro b _ hbi
        simp [y, hbi]
      · simp
    have hyS : InS n y := by
      apply (inS_iff_dvd y).2
      rw [hws]
      exact ⟨i.val + 1, Nat.mul_comm _ _⟩
    have hy0 : y ≠ 0 := by
      intro hy
      have hi := congrFun hy i
      simp [y] at hi
      omega
    have hyle : y ≤ x := by
      intro j
      by_cases hji : j = i
      · subst j
        simp only [y, if_pos rfl]
        omega
      · simp [y, hji]
    have hyx : y ≠ x := by
      intro hyx
      have hi := congrFun hyx i
      simp [y] at hi
      omega
    exact hxMin.2.2 y hyS hy0 hyx hyle
  let e : {x // x ∈ {x : M n | Irred n x}} → (Fin (n - 1) → Fin (n + 1)) :=
    fun x i => ⟨x.1 i, Nat.lt_succ_of_le (coord_bound x.1 x.2 i)⟩
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    funext i
    have hi := congrFun hab i
    exact congrArg Fin.val hi
  refine ⟨?_, irred_min, ?_⟩
  · intro x hxS
    exact gen_aux (total x) x rfl hxS
  · exact Set.finite_coe_iff.mp (Finite.of_injective e he)
