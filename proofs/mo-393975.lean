import OMAStatements.S_mo_393975
import Mathlib

/-!
The weight sum is additive, so the set S of zero-sum vectors is closed under addition and under
subtraction of a smaller element of S. (a) Strong induction on the total size: a reducible nonzero
element splits into two nonzero elements of S of smaller size. (b) A proper nonzero sub-element y of
x in S gives the splitting x = y + (x - y), and conversely a splitting x = y + z has y ≤ x.
(c) An irreducible x has all coordinates at most n, since otherwise n times a unit vector, which lies
in S, would be a proper nonzero sub-element; such vectors form a finite set.
-/

open OMA.S_mo_393975 in
theorem OMA.solution : type_of% @OMA.S_mo_393975.main := by
  intro n hn
  have wadd : ∀ x y : M n, weightSum n (x + y) = weightSum n x + weightSum n y := by
    intro x y
    simp only [weightSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hdec : ∀ x y : M n, y ≤ x → x = y + (x - y) := by
    intro x y h
    funext i
    have h1 : y i ≤ x i := h i
    show x i = y i + (x i - y i)
    omega
  have Sadd : ∀ x y : M n, InS n x → InS n y → InS n (x + y) := by
    intro x y hx hy
    unfold InS at *
    rw [wadd]
    have := hx.add hy
    rwa [add_zero] at this
  have Ssub : ∀ x y : M n, y ≤ x → InS n x → InS n y → InS n (x - y) := by
    intro x y h hx hy
    unfold InS at *
    have h2 : weightSum n y + weightSum n (x - y) ≡ 0 + 0 [MOD n] := by
      rw [← wadd, ← hdec x y h, add_zero]
      exact hx
    exact Nat.ModEq.add_left_cancel hy h2
  have pos : ∀ w : M n, w ≠ 0 → 0 < ∑ i, w i := by
    intro w hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hi' : w i ≠ 0 := hi
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi')
      (Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i))
  have hA : ∀ k, ∀ x : M n, ∑ i, x i = k → InS n x →
      ∃ l : List (M n), (∀ y ∈ l, Irred n y) ∧ l.sum = x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hk hx
      by_cases h0 : x = 0
      · refine ⟨[], fun y hy => absurd hy List.not_mem_nil, ?_⟩
        rw [List.sum_nil, h0]
      by_cases hI : Irred n x
      · refine ⟨[x], fun y hy => ?_, List.sum_singleton⟩
        rw [List.mem_singleton] at hy
        rw [hy]
        exact hI
      obtain ⟨y, z, hy, hz, hxyz, hy0, hz0⟩ :
          ∃ y z : M n, InS n y ∧ InS n z ∧ x = y + z ∧ y ≠ 0 ∧ z ≠ 0 := by
        by_contra hc
        apply hI
        refine ⟨hx, h0, fun y z hy hz e => ?_⟩
        by_contra hne
        rw [not_or] at hne
        exact hc ⟨y, z, hy, hz, e, hne.1, hne.2⟩
      have hs : ∑ i, x i = ∑ i, y i + ∑ i, z i := by
        simp only [hxyz, Pi.add_apply, Finset.sum_add_distrib]
      have py := pos y hy0
      have pz := pos z hz0
      obtain ⟨ly, hly1, hly2⟩ := ih (∑ i, y i) (by omega) y rfl hy
      obtain ⟨lz, hlz1, hlz2⟩ := ih (∑ i, z i) (by omega) z rfl hz
      refine ⟨ly ++ lz, fun w hw => (List.mem_append.mp hw).elim (hly1 w) (hlz1 w), ?_⟩
      rw [List.sum_append, hly2, hlz2, hxyz]
  have hB : ∀ x : M n, Irred n x ↔ MinimalZeroSum n x := by
    intro x
    constructor
    · rintro ⟨hx, h0, hirr⟩
      refine ⟨hx, h0, fun y hy hy0 hyx hle => ?_⟩
      rcases hirr y (x - y) hy (Ssub x y hle hx hy) (hdec x y hle) with h | h
      · exact hy0 h
      · apply hyx
        funext i
        have h1 : x i - y i = 0 := congrFun h i
        have h2 : y i ≤ x i := hle i
        omega
    · rintro ⟨hx, h0, hmin⟩
      refine ⟨hx, h0, fun y z hy hz e => ?_⟩
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      right
      have hle : y ≤ x := fun i => by
        have h1 : x i = y i + z i := congrFun e i
        show y i ≤ x i
        omega
      by_cases hyx : y = x
      · funext i
        have h1 : x i = y i + z i := congrFun e i
        have h2 : y i = x i := congrFun hyx i
        show z i = 0
        omega
      · exact absurd hle (hmin y hy hy0 hyx)
  refine ⟨fun x hx => hA _ x rfl hx, hB, ?_⟩
  have bound : ∀ x : M n, Irred n x → ∀ i, x i ≤ n := by
    intro x hx i
    obtain ⟨_, _, hmin⟩ := (hB x).mp hx
    by_contra hlt
    rw [not_le] at hlt
    have hyS : InS n (Pi.single i n) := by
      unfold InS weightSum
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
      exact Nat.modEq_zero_iff_dvd.mpr (Dvd.intro_left _ rfl)
    have hy0 : (Pi.single i n : M n) ≠ 0 := by
      intro h
      have h1 := congrFun h i
      rw [Pi.single_eq_same] at h1
      have h2 : n = 0 := h1
      omega
    have hyx : (Pi.single i n : M n) ≠ x := by
      intro h
      have h1 := congrFun h i
      rw [Pi.single_eq_same] at h1
      omega
    apply hmin _ hyS hy0 hyx
    intro j
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same]
      exact hlt.le
    · rw [Pi.single_eq_of_ne hj]
      exact Nat.zero_le _
  exact (Set.Finite.pi (fun _ : Fin (n - 1) => Set.finite_Iic n)).subset
    (fun x hx i _ => bound x hx i)
