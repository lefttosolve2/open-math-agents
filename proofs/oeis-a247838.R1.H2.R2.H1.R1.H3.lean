import OMAReductions.R_oeis_a247838_R1_H2_R2_H1_R1

/-!
For a prime q up to 100, test the geometric sum at every odd base residue
and compare it with an odd power of q. At q=47 the same exponent must
pass seven tests simultaneously. The common period for that case is 840.
-/
-- Credit: @magnusbjorklof
open Finset
namespace RepunitScreen

private def geom (m x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (geom m x n * x+1)%m

private theorem geom_spec {m x r : ℕ} (h : x ≡ r [MOD m]) (d : ℕ) :
    geom m x d ≡ (∑ j ∈ range d, r^j) [MOD m] := by
  induction d with
  | zero => simp [geom,Nat.ModEq]
  | succ n ih =>
    rw [geom,sum_range_succ']
    simp only [pow_succ,← sum_mul,pow_zero]
    exact (Nat.mod_modEq _ _).trans ((ih.mul h).add_right 1)

private theorem test {q r b d m period : ℕ} (bad : List ℕ)
    (hm : 0 < m) (power : q^period ≡ 1 [MOD m])
    (bases : ∀ i : Fin m, bad.contains (geom m (2*i.val+1) d) = false)
    (odd : Odd r) (eq : (∑ j ∈ range d, r^j) = q^b) :
    bad.contains (q^(b%period)%m) = false := by
  obtain ⟨x,rfl⟩ := odd
  have base := bases ⟨x%m,Nat.mod_lt _ hm⟩
  have h := geom_spec (((Nat.mod_modEq x m).mul_left 2).add_right 1) d
  rw [eq] at h
  have cut : q^b ≡ q^(b%period) [MOD m] := by
    calc
      q^b = q^(b%period) * (q^period)^(b/period) := by
        rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ ≡ q^(b%period) * 1^(b/period) [MOD m] :=
        (power.pow _).mul_left _
      _ = q^(b%period) := by simp
  have geolt (n : ℕ) : geom m (2*(x%m)+1) n < m := by
    cases n with
    | zero => exact hm
    | succ n => exact Nat.mod_lt _ hm
  have res := h.trans cut
  change geom m (2*(x%m)+1) d % m = _ at res
  rw [Nat.mod_eq_of_lt (geolt d)] at res
  exact res ▸ base

private theorem exclude_11_5 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 5, r^j) = 11^b) : False := by
  let bad4 : List ℕ := [3]
  have h4 := test (m := 4) (period := 2) bad4 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad4.contains (11^z.val%4) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h4
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_29_7 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 7, r^j) = 29^b) : False := by
  let bad3 : List ℕ := [2]
  have h3 := test (m := 3) (period := 2) bad3 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad3.contains (29^z.val%3) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h3
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_31_5 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 5, r^j) = 31^b) : False := by
  let bad4 : List ℕ := [3]
  have h4 := test (m := 4) (period := 2) bad4 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad4.contains (31^z.val%4) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h4
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_41_5 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 5, r^j) = 41^b) : False := by
  let bad7 : List ℕ := [6]
  have h7 := test (m := 7) (period := 2) bad7 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad7.contains (41^z.val%7) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h7
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_53_13 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 13, r^j) = 53^b) : False := by
  let bad3 : List ℕ := [2]
  have h3 := test (m := 3) (period := 2) bad3 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad3.contains (53^z.val%3) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h3
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_59_29 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 29, r^j) = 59^b) : False := by
  let bad4 : List ℕ := [3]
  have h4 := test (m := 4) (period := 2) bad4 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad4.contains (59^z.val%4) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h4
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_67_11 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 11, r^j) = 67^b) : False := by
  let bad17 : List ℕ := [16]
  have h17 := test (m := 17) (period := 2) bad17 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad17.contains (67^z.val%17) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h17
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_71_5 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 5, r^j) = 71^b) : False := by
  let bad4 : List ℕ := [3]
  have h4 := test (m := 4) (period := 2) bad4 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad4.contains (71^z.val%4) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h4
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_71_7 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 7, r^j) = 71^b) : False := by
  let bad3 : List ℕ := [2]
  have h3 := test (m := 3) (period := 2) bad3 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad3.contains (71^z.val%3) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h3
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_79_13 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 13, r^j) = 79^b) : False := by
  let bad4 : List ℕ := [3]
  have h4 := test (m := 4) (period := 2) bad4 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad4.contains (79^z.val%4) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h4
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_83_41 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 41, r^j) = 83^b) : False := by
  let bad4 : List ℕ := [3]
  have h4 := test (m := 4) (period := 2) bad4 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad4.contains (83^z.val%4) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h4
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_89_11 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 11, r^j) = 89^b) : False := by
  let bad5 : List ℕ := [4]
  have h5 := test (m := 5) (period := 2) bad5 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 2, z.val%2 = 1 →
      bad5.contains (89^z.val%5) = false → False := by decide
  apply finite ⟨b%2,Nat.mod_lt _ (by decide)⟩ _ h5
  change b%2%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2)]
  exact Nat.odd_iff.mp bo

private theorem exclude_23_11 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 11, r^j) = 23^b) : False := by
  let bad41 : List ℕ := [4, 23, 25, 31, 40]
  have h41 := test (m := 41) (period := 10) bad41 (by decide) (by decide) (by decide) ro eq
  have finite : ∀ z : Fin 10, z.val%2 = 1 →
      bad41.contains (23^z.val%41) = false → False := by decide
  apply finite ⟨b%10,Nat.mod_lt _ (by decide)⟩ _ h41
  change b%10%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 10)]
  exact Nat.odd_iff.mp bo

private theorem common_period {q m n t : ℕ} (h : q^n ≡ 1 [MOD m]) (e : n*t=840) :
    q^840 ≡ 1 [MOD m] := by
  rw [← e,pow_mul]
  simpa only [one_pow] using h.pow t

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem exclude_47_23 {r b : ℕ} (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range 23, r^j) = 47^b) : False := by
  let bad7 : List ℕ := [6]
  have h7 := test (m := 7) (period := 840) bad7 (by decide)
    (common_period (n := 6) (t := 140) (by decide) (by decide)) (by decide) ro eq
  let bad11 : List ℕ := [4, 5]
  have h11 := test (m := 11) (period := 840) bad11 (by decide)
    (common_period (n := 5) (t := 168) (by decide) (by decide)) (by decide) ro eq
  let bad31 : List ℕ := [8]
  have h31 := test (m := 31) (period := 840) bad31 (by decide)
    (common_period (n := 5) (t := 168) (by decide) (by decide)) (by decide) ro eq
  let bad71 : List ℕ := [13, 17, 35, 39, 47, 61, 70]
  have h71 := test (m := 71) (period := 840) bad71 (by decide)
    (common_period (n := 70) (t := 12) (by decide) (by decide)) (by decide) ro eq
  let bad127 : List ℕ := [38, 73, 94, 100]
  have h127 := test (m := 127) (period := 840) bad127 (by decide)
    (common_period (n := 21) (t := 40) (by decide) (by decide)) (by decide) ro eq
  let bad211 : List ℕ := [34, 84, 101, 161, 182]
  have h211 := test (m := 211) (period := 840) bad211 (by decide)
    (common_period (n := 105) (t := 8) (by decide) (by decide)) (by decide) ro eq
  let bad701 : List ℕ := [44, 338, 363, 657]
  have h701 := test (m := 701) (period := 840) bad701 (by decide)
    (common_period (n := 140) (t := 6) (by decide) (by decide)) (by decide) ro eq
  have finite : ∀ z : Fin 840, z.val%2 = 1 →
      bad7.contains (47^z.val%7) = false →
      bad11.contains (47^z.val%11) = false →
      bad31.contains (47^z.val%31) = false →
      bad71.contains (47^z.val%71) = false →
      bad127.contains (47^z.val%127) = false →
      bad211.contains (47^z.val%211) = false →
      bad701.contains (47^z.val%701) = false → False := by decide
  apply finite ⟨b%840,Nat.mod_lt _ (by decide)⟩ _ h7 h11 h31 h71 h127 h211 h701
  change b%840%2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 840)]
  exact Nat.odd_iff.mp bo

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem classify : ∀ q d : Fin 101, q.val.Prime → d.val.Prime →
    5 ≤ d.val → d.val ∣ q.val-1 →
    (q.val,d.val) ∈ ([(11,5), (23,11), (29,7), (31,5), (41,5), (43,7), (47,23), (53,13), (59,29), (61,5), (67,11), (71,5), (71,7), (79,13), (83,41), (89,11)] : List (ℕ × ℕ)) := by decide

theorem small (q d r b : ℕ) (qp : q.Prime) (bound : q ≤ 100) (dp : d.Prime)
    (lo : 5 ≤ d) (dv : d ∣ q-1) (ro : Odd r) (bo : Odd b)
    (eq : (∑ j ∈ range d, r^j) = q^b) :
    (q=43 ∧ d=7) ∨ (q=61 ∧ d=5) := by
  have pos := qp.two_le
  have db := Nat.le_of_dvd (by omega : 0 < q-1) dv
  have cls := classify ⟨q,by omega⟩ ⟨d,by omega⟩ qp dp lo dv
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cls
  rcases cls with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (exclude_11_5 ro bo eq).elim
  · exact (exclude_23_11 ro bo eq).elim
  · exact (exclude_29_7 ro bo eq).elim
  · exact (exclude_31_5 ro bo eq).elim
  · exact (exclude_41_5 ro bo eq).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact (exclude_47_23 ro bo eq).elim
  · exact (exclude_53_13 ro bo eq).elim
  · exact (exclude_59_29 ro bo eq).elim
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (exclude_67_11 ro bo eq).elim
  · exact (exclude_71_5 ro bo eq).elim
  · exact (exclude_71_7 ro bo eq).elim
  · exact (exclude_79_13 ro bo eq).elim
  · exact (exclude_83_41 ro bo eq).elim
  · exact (exclude_89_11 ro bo eq).elim

end RepunitScreen

theorem OMA.solution : OMA.R_oeis_a247838_R1_H2_R2_H1_R1.H3 := RepunitScreen.small
