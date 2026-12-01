import FormalConjectures.GreensOpenProblems.«27»

open Finset Green27 in
theorem OMA.solution : type_of% @Green27.green_27.variants.previous_upper := by
  apply Asymptotics.IsBigO.of_bound 10
  rw [primesAtTop, Filter.eventually_inf_principal]
  filter_upwards [Filter.eventually_ge_atTop 16] with p hp16 hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI := Fact.mk hp
  let s := p.sqrt; let k := s + 1
  have hs4 : 4 ≤ s := Nat.le_sqrt.2 hp16
  have hss : p < k * k := Nat.lt_succ_sqrt p
  have h2k : 2 * k < p := by dsimp [k]; nlinarith [Nat.sqrt_le p]
  let A : Finset (ZMod p) := (range (3 * k)).image Nat.cast ∪
    (range (s + 3)).image fun j => ((j * k : ℕ) : ZMod p)
  have mP {x : ℕ} (h : x < 3 * k) : (x : ZMod p) ∈ A :=
    mem_union_left _ (mem_image.2 ⟨x, mem_range.2 h, rfl⟩)
  have hno : HasNoUniqueRepresentation A := by
    rw [HasNoUniqueRepresentation, Set.eq_empty_iff_forall_notMem]
    rintro n ⟨⟨a, b⟩, -, -, -, h4⟩
    let u := if 2 * k ≤ n.val then n.val else n.val + p
    have hun : (u : ZMod p) = n := by dsimp [u]; split_ifs <;> simp
    have hu2 : 2 * k ≤ u := by dsimp [u]; split_ifs <;> omega
    have hu3 : u < k * (s + 3) := by dsimp [u, k] at *; split_ifs <;> have := n.val_lt <;> nlinarith
    let j := u / k
    have hjk1 : j * k ≤ u := Nat.div_mul_le_self u k
    have hjk2 : u < j * k + k := Nat.lt_div_mul_add (by omega)
    have hj2 : 2 ≤ j := (Nat.le_div_iff_mul_le (by omega)).2 hu2
    have hjM : j < s + 3 := Nat.div_lt_of_lt_mul hu3
    have e1 := Nat.sub_one_mul j k; have e2 := Nat.sub_mul j 2 k
    have hne {x y : ℕ} (h1 : y < x) (h2 : x - y < p) : (x : ZMod p) ≠ y := fun h => by
      rw [← sub_eq_zero, ← Nat.cast_sub h1.le, ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (by omega) h; omega
    have G (i : ℕ) (hi : i < s + 3) (h1 : i * k ≤ u) (h2 : u - i * k < 3 * k) :
        ((i * k : ℕ) : ZMod p) = a ∨ ((i * k : ℕ) : ZMod p) = b := by
      have := h4 _ (mP h2) _ (mem_union_right _ (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩))
        (by rw [← Nat.cast_add, Nat.sub_add_cancel h1, hun])
      tauto
    have d1 := hne (show (j - 1) * k < j * k by omega) (by omega)
    have d2 := hne (show (j - 2) * k < j * k by omega) (by omega)
    have d3 := hne (show (j - 2) * k < (j - 1) * k by omega) (by omega)
    rcases G j hjM hjk1 (by omega) with h | h <;>
    rcases G (j - 1) (by omega) (by omega) (by omega) with h' | h' <;>
    rcases G (j - 2) (by omega) (by omega) (by omega) with h'' | h'' <;>
      first | exact d1 (h.trans h'.symm) | exact d2 (h.trans h''.symm) | exact d3 (h'.trans h''.symm)
  have hA2 : 2 ≤ A.card := (card_pair (zero_ne_one' (ZMod p))).symm.le.trans <|
    card_le_card fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · exact mod_cast mP (x := 0) (by omega)
      · rw [mem_singleton.1 hx]; exact mod_cast mP (x := 1) (by omega)
  have hmle : m p ≤ A.card := csInf_le ⟨0, by rintro _ ⟨_, -, -, rfl⟩; positivity⟩ ⟨A, hA2, hno, rfl⟩
  have hcard : A.card ≤ 3 * k + (s + 3) :=
    (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans (by simp))
  have hm0 : 0 ≤ m p := Real.sInf_nonneg (by rintro _ ⟨_, -, -, rfl⟩; positivity)
  rw [Real.norm_of_nonneg hm0,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have : (A.card : ℝ) ≤ 4 * s + 6 := mod_cast (show A.card ≤ 4 * s + 6 by omega)
  linarith [Real.nat_sqrt_le_real_sqrt (a := p),
    Real.one_le_sqrt.2 (show (1 : ℝ) ≤ p by exact_mod_cast (by omega : 1 ≤ p))]
