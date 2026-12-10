import OMAStatements.S_mo_349248
import Mathlib

namespace M349248

def sumL (n u d m : ℕ) : ℕ := ((List.range (u+1)).map fun q => (n+q*d)^m).sum

theorem sumL_eq (n u d m : ℕ) : ∑ q ∈ Finset.range (u+1), (n+q*d)^m = sumL n u d m := by
  unfold sumL
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

def noPow (S m : ℕ) : Bool := Nat.blt (100^m) S || (List.range 101).all (fun a => !(Nat.beq (a^m) S))

theorem noPow_spec (S m : ℕ) (h : noPow S m = true) (a : ℕ) (ha : a ≤ 100) : S ≠ a ^ m := by
  unfold noPow at h
  intro hS
  subst hS
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have h1 : 100 ^ m < a ^ m := Nat.blt_eq.mp h
    have h2 : a ^ m ≤ 100 ^ m := Nat.pow_le_pow_left ha m
    omega
  · rw [List.all_eq_true] at h
    have := h a (List.mem_range.mpr (by omega))
    simp [Nat.beq_refl] at this

def chkN (n : ℕ) : Bool :=
  (List.range' 1 10).all fun u => (List.range' 1 20).all fun d => (List.range' 4 7).all fun m =>
    noPow (sumL n u d m) m

theorem chkN_spec (n : ℕ) (h : chkN n = true) (u : ℕ) (hu : u ∈ Finset.Icc 1 10)
    (d : ℕ) (hd : d ∈ Finset.Icc 1 20) (m : ℕ) (hm : m ∈ Finset.Icc 4 10) :
    noPow (sumL n u d m) m = true := by
  unfold chkN at h
  simp only [List.all_eq_true, List.mem_range'_1] at h
  simp only [Finset.mem_Icc] at hu hd hm
  exact h u (by omega) d (by omega) m (by omega)

theorem c1 : chkN 1 = true := by decide +kernel
theorem c2 : chkN 2 = true := by decide +kernel
theorem c3 : chkN 3 = true := by decide +kernel
theorem c4 : chkN 4 = true := by decide +kernel
theorem c5 : chkN 5 = true := by decide +kernel
theorem c6 : chkN 6 = true := by decide +kernel
theorem c7 : chkN 7 = true := by decide +kernel
theorem c8 : chkN 8 = true := by decide +kernel
theorem c9 : chkN 9 = true := by decide +kernel
theorem c10 : chkN 10 = true := by decide +kernel
theorem c11 : chkN 11 = true := by decide +kernel
theorem c12 : chkN 12 = true := by decide +kernel
theorem c13 : chkN 13 = true := by decide +kernel
theorem c14 : chkN 14 = true := by decide +kernel
theorem c15 : chkN 15 = true := by decide +kernel
theorem c16 : chkN 16 = true := by decide +kernel
theorem c17 : chkN 17 = true := by decide +kernel
theorem c18 : chkN 18 = true := by decide +kernel
theorem c19 : chkN 19 = true := by decide +kernel
theorem c20 : chkN 20 = true := by decide +kernel
theorem c21 : chkN 21 = true := by decide +kernel
theorem c22 : chkN 22 = true := by decide +kernel
theorem c23 : chkN 23 = true := by decide +kernel
theorem c24 : chkN 24 = true := by decide +kernel
theorem c25 : chkN 25 = true := by decide +kernel
theorem c26 : chkN 26 = true := by decide +kernel
theorem c27 : chkN 27 = true := by decide +kernel
theorem c28 : chkN 28 = true := by decide +kernel
theorem c29 : chkN 29 = true := by decide +kernel
theorem c30 : chkN 30 = true := by decide +kernel
theorem c31 : chkN 31 = true := by decide +kernel
theorem c32 : chkN 32 = true := by decide +kernel
theorem c33 : chkN 33 = true := by decide +kernel
theorem c34 : chkN 34 = true := by decide +kernel
theorem c35 : chkN 35 = true := by decide +kernel
theorem c36 : chkN 36 = true := by decide +kernel
theorem c37 : chkN 37 = true := by decide +kernel
theorem c38 : chkN 38 = true := by decide +kernel
theorem c39 : chkN 39 = true := by decide +kernel
theorem c40 : chkN 40 = true := by decide +kernel
theorem c41 : chkN 41 = true := by decide +kernel
theorem c42 : chkN 42 = true := by decide +kernel
theorem c43 : chkN 43 = true := by decide +kernel
theorem c44 : chkN 44 = true := by decide +kernel
theorem c45 : chkN 45 = true := by decide +kernel
theorem c46 : chkN 46 = true := by decide +kernel
theorem c47 : chkN 47 = true := by decide +kernel
theorem c48 : chkN 48 = true := by decide +kernel
theorem c49 : chkN 49 = true := by decide +kernel
theorem c50 : chkN 50 = true := by decide +kernel
theorem c51 : chkN 51 = true := by decide +kernel
theorem c52 : chkN 52 = true := by decide +kernel
theorem c53 : chkN 53 = true := by decide +kernel
theorem c54 : chkN 54 = true := by decide +kernel
theorem c55 : chkN 55 = true := by decide +kernel
theorem c56 : chkN 56 = true := by decide +kernel
theorem c57 : chkN 57 = true := by decide +kernel
theorem c58 : chkN 58 = true := by decide +kernel
theorem c59 : chkN 59 = true := by decide +kernel
theorem c60 : chkN 60 = true := by decide +kernel

theorem allN : ∀ n ∈ Finset.Icc 1 60, chkN n = true := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60

end M349248

open M349248 in
theorem OMA.solution : type_of% @OMA.S_mo_349248.main := by
  intro n hn u hu d hd a ha m hm
  rw [sumL_eq]
  exact noPow_spec _ _ (chkN_spec n (allN n hn) u hu d hd m hm) a (Finset.mem_Icc.mp ha).2

