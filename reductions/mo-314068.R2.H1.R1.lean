import OMAReductions.R_mo_314068_R2

namespace OMA.R_mo_314068_R2_H1_R1

open OMA.S_mo_314068

private theorem empty_order_filter (X : Type) [Group X] [Fintype X]
    (d : ℕ) (hd : ¬ d ∣ Fintype.card X) :
    (Finset.univ.filter (fun x : X => orderOf x = d)) = ∅ := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro hx
  apply hd
  rw [← hx]
  exact orderOf_dvd_card

private theorem odd_order_filters (X : Type) [Group X] [Fintype X]
    (ho : Odd (Fintype.card X)) :
    (Finset.univ.filter (fun x : X => orderOf x = 2)) = ∅ ∧
    (Finset.univ.filter (fun x : X => orderOf x = 4)) = ∅ := by
  obtain ⟨k, hk⟩ := ho
  constructor
  · apply empty_order_filter
    omega
  · apply empty_order_filter
    omega

private theorem small_subgroup (X : Type) [Group X] [Fintype X]
    (ho : Odd (Fintype.card X)) (K : Subgroup X)
    (p : X → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ x ∈ K) (hx : ∃ x, ¬ p x) :
    3 * (Finset.univ.filter p).card ≤ Fintype.card X ∧
    (Finset.univ.filter p).card ∣ Fintype.card X := by
  have hproper : K ≠ ⊤ := by
    obtain ⟨x, hx⟩ := hx
    intro he
    apply hx
    apply (hp x).mpr
    rw [he]
    exact Subgroup.mem_top x
  have hc : (Finset.univ.filter p).card = Nat.card K := by
    rw [← Fintype.card_subtype p, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hp)
  have hm : K.index * Nat.card K = Fintype.card X := by
    rw [K.index_mul_card, Nat.card_eq_fintype_card]
  have hi : K.index ≠ 1 := by
    intro hi
    exact hproper (Subgroup.index_eq_one.mp hi)
  have hi0 : K.index ≠ 0 := by
    intro hi0
    rw [hi0, zero_mul] at hm
    have hp0 : 0 < Fintype.card X := Fintype.card_pos
    omega
  have hi2 : K.index ≠ 2 := by
    intro hi2
    rw [hi2] at hm
    obtain ⟨k, hk⟩ := ho
    omega
  have hi3 : 3 ≤ K.index := by omega
  rw [hc]
  constructor
  · calc
      3 * Nat.card K ≤ K.index * Nat.card K :=
        Nat.mul_le_mul_right _ hi3
      _ = Fintype.card X := hm
  · exact ⟨K.index, by rw [Nat.mul_comm]; exact hm.symm⟩

private theorem commuting_row (X : Type) [Group X] [Fintype X]
    [DecidableEq X] (ho : Odd (Fintype.card X))
    (x : X) (hx : ∃ y, x * y ≠ y * x) :
    3 * (Finset.univ.filter (fun y : X => x * y = y * x)).card ≤
      Fintype.card X ∧
    (Finset.univ.filter (fun y : X => x * y = y * x)).card ∣
      Fintype.card X := by
  apply small_subgroup X ho (Subgroup.centralizer ({x} : Set X))
  · intro y
    simp [Subgroup.mem_centralizer_iff, eq_comm]
  · exact hx

private theorem nonabelian_not_prime (X : Type) [Group X] [Fintype X]
    [DecidableEq X] (ho : Odd (Fintype.card X))
    (hn : ∃ x y : X, x * y ≠ y * x) :
    ¬ (Fintype.card X).Prime := by
  obtain ⟨x, y, hxy⟩ := hn
  obtain ⟨hle, hdvd⟩ := commuting_row X ho x ⟨y, hxy⟩
  have hx : x ≠ 1 := by
    intro hx
    apply hxy
    rw [hx, one_mul, mul_one]
  have htwo :
      1 < (Finset.univ.filter (fun z : X => x * z = z * x)).card := by
    apply Finset.one_lt_card.mpr
    refine ⟨x, ?_, 1, ?_, hx⟩
    · simp
    · simp
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · omega

private theorem noncommuting_lower_bound (X : Type) [Group X] [Fintype X]
    [DecidableEq X] (ho : Odd (Fintype.card X))
    (hn : ∃ x y : X, x * y ≠ y * x) :
    4 * (Fintype.card X) ^ 2 ≤
      9 * (Finset.univ.filter
        (fun v : X × X => v.1 * v.2 ≠ v.2 * v.1)).card := by
  classical
  let p : X → Prop := fun x => ∀ y : X, x * y = y * x
  let S := Finset.univ.filter (fun x : X => ¬ p x)
  let r : X → ℕ := fun x =>
    (Finset.univ.filter (fun y : X => x * y ≠ y * x)).card
  have hcenter :
      3 * (Finset.univ.filter p).card ≤ Fintype.card X := by
    have hp : ∀ x : X, p x ↔ x ∈ Subgroup.center X := by
      intro x
      simp [p, Subgroup.mem_center_iff, eq_comm]
    have hx : ∃ x : X, ¬ p x := by
      obtain ⟨x, y, hxy⟩ := hn
      exact ⟨x, fun h => hxy (h y)⟩
    exact (small_subgroup X ho (Subgroup.center X) p hp hx).1
  have hS : 2 * Fintype.card X ≤ 3 * S.card := by
    have hc : (Finset.univ.filter p).card +
        (Finset.univ.filter (fun x : X => ¬ p x)).card =
        (Finset.univ : Finset X).card :=
      Finset.card_filter_add_card_filter_not p
    have hSeq : (Finset.univ.filter (fun x : X => ¬ p x)).card = S.card := by
      congr 1
    rw [Finset.card_univ, hSeq] at hc
    omega
  have hrow : ∀ x ∈ S, 2 * Fintype.card X ≤ 3 * r x := by
    intro x hx
    have hnp : ¬ p x := (Finset.mem_filter.mp hx).2
    have hxy : ∃ y : X, x * y ≠ y * x := by
      by_contra h
      apply hnp
      intro y
      by_contra hy
      exact h ⟨y, hy⟩
    have hle := (commuting_row X ho x hxy).1
    have hc : (Finset.univ.filter (fun y : X => x * y = y * x)).card +
        (Finset.univ.filter (fun y : X => ¬ x * y = y * x)).card =
        (Finset.univ : Finset X).card :=
      Finset.card_filter_add_card_filter_not (fun y : X => x * y = y * x)
    have hr : (Finset.univ.filter (fun y : X => ¬ x * y = y * x)).card = r x := by
      congr 1
    rw [Finset.card_univ, hr] at hc
    omega
  have hsum :
      S.card * (2 * Fintype.card X) ≤
        3 * (∑ x : X, r x) := by
    calc
      S.card * (2 * Fintype.card X) =
          ∑ _x ∈ S, 2 * Fintype.card X := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, 3 * r x := Finset.sum_le_sum hrow
      _ ≤ ∑ x : X, 3 * r x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.subset_univ S
        · intro x _ _
          exact Nat.zero_le _
      _ = 3 * (∑ x : X, r x) := by rw [Finset.mul_sum]
  have hcount :
      (Finset.univ.filter
        (fun v : X × X => v.1 * v.2 ≠ v.2 * v.1)).card =
      ∑ x : X, r x := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [r, Finset.card_filter]
  rw [hcount]
  have hm := Nat.mul_le_mul_right (2 * Fintype.card X) hS
  nlinarith only [hm, hsum]

private theorem orders_five_seven_bound (X : Type) [Group X] [Fintype X]
    [DecidableEq X] :
    (Finset.univ.filter (fun x : X => orderOf x = 5)).card +
    (Finset.univ.filter (fun x : X => orderOf x = 7)).card ≤
      Fintype.card X := by
  let A := Finset.univ.filter (fun x : X => orderOf x = 5)
  let B := Finset.univ.filter (fun x : X => orderOf x = 7)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h5 := (Finset.mem_filter.mp hx).2
    have h7 := (Finset.mem_filter.mp hy).2
    omega
  calc
    A.card + B.card = (A ∪ B).card :=
      (Finset.card_union_of_disjoint hd).symm
    _ ≤ (Finset.univ : Finset X).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card X := Finset.card_univ

private theorem small_odd_nonprime (n : ℕ) (ho : Odd n)
    (hp : ¬ n.Prime) (hb : 4 * n ^ 2 ≤ 54 * n) :
    ¬ 5 ∣ n ∧ ¬ 7 ∣ n := by
  have hn : n ≤ 13 := by
    by_contra h
    have h14 : 14 ≤ n := by omega
    have hm := Nat.mul_le_mul_right n h14
    nlinarith
  have h5 : n ≠ 5 := by
    intro h
    apply hp
    rw [h]
    decide
  have h7 : n ≠ 7 := by
    intro h
    apply hp
    rw [h]
    decide
  obtain ⟨k, hk⟩ := ho
  omega

def H1 : Prop :=
  ∀ (X : Type) [Group X] [Fintype X] [DecidableEq X], Odd (Fintype.card X) →
    let n : ℤ := Fintype.card X
    let t3 : ℤ := (Finset.univ.filter (fun x : X => orderOf x = 3)).card
    let t5 : ℤ := (Finset.univ.filter (fun x : X => orderOf x = 5)).card
    let t7 : ℤ := (Finset.univ.filter (fun x : X => orderOf x = 7)).card
    let N : ℤ := (Finset.univ.filter (fun v : X × X => v.1 * v.2 ≠ v.2 * v.1)).card
    24 * (OMA.S_mo_314068.goodCount X 4 2 : ℤ) =
      15 * n * (n - 1) * (n - 3) - 12 * n * t3 * (n - 3) -
      48 * n * (n - 1 - t3) + 18 * n * t5 + 8 * n * t7 + 3 * n * N

def H2 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H],
  Even (Fintype.card G) →
  Fintype.card G=Fintype.card H →
  (Finset.univ.filter (fun g : G => g*g≠1)).card=(Finset.univ.filter (fun h : H => h*h≠1)).card →
  (((Finset.univ.filter (fun a : G => orderOf a=2)).offDiag).filter (fun v => v.1*v.2=v.2*v.1)).card + (Finset.univ.filter (fun a : G => orderOf a=3)).card + 3*(Finset.univ.filter (fun a : G => orderOf a=4)).card =
  (((Finset.univ.filter (fun a : H => orderOf a=2)).offDiag).filter (fun v => v.1*v.2=v.2*v.1)).card + (Finset.univ.filter (fun a : H => orderOf a=3)).card + 3*(Finset.univ.filter (fun a : H => orderOf a=4)).card →
  (Finset.univ.filter (fun x : G => orderOf x=(Fintype.card G).minFac)).card =
  (Finset.univ.filter (fun x : H => orderOf x=(Fintype.card G).minFac)).card →
  (∀ k : ℕ, 2≤k → (∀ g : G, g≠1 → 3≤orderOf g) → (∀ h : H, h≠1 → 3≤orderOf h) →
    (∀ g : G, orderOf g ∣ k) → (∀ h : H, orderOf h ∣ k) →
    (Finset.univ.filter (fun B : Finset G => B.card=k ∧ ∃ g : G, g≠1 ∧ B.image (g*·)=B)).card =
    (Finset.univ.filter (fun B : Finset H => B.card=k ∧ ∃ h : H, h≠1 ∧ B.image (h*·)=B)).card) →
  (¬∃ n : ℕ, Odd n ∧ Fintype.card G=2*n ∧ (Finset.univ.filter (fun g : G => orderOf g=2)).card=n) →
  (¬∃ p : ℕ, p.Prime ∧ ∀ a : G, a≠1 → orderOf a=p) →
  ¬IsCyclic G → (∀ x y : G, x*y=y*x) → (∃ x y : H, x*y≠y*x) →
  (∀ m i : ℕ, 1 ≤ m → i ≤ m → goodCount G m i=goodCount H m i) → False

theorem main : H1 → H2 → OMA.R_mo_314068_R2.H1 := by
  intro h1 h2 G H _ _ _ _ _ _ hcard hsquare htriple hmin hperiod
    hdihedral hexponent hcyclic hcomm hnoncomm hgood
  by_cases hev : Even (Fintype.card G)
  · exact h2 G H hev hcard hsquare htriple hmin hperiod hdihedral
      hexponent hcyclic hcomm hnoncomm hgood
  have hoddG : Odd (Fintype.card G) := Nat.not_even_iff_odd.mp hev
  have hoddH : Odd (Fintype.card H) := by
    rw [← hcard]
    exact hoddG
  obtain ⟨hg2, hg4⟩ := odd_order_filters G hoddG
  obtain ⟨hh2, hh4⟩ := odd_order_filters H hoddH
  have ht3 :
      (Finset.univ.filter (fun x : G => orderOf x = 3)).card =
      (Finset.univ.filter (fun x : H => orderOf x = 3)).card := by
    simpa [hg2, hg4, hh2, hh4] using htriple
  have hzero :
      (Finset.univ.filter
        (fun v : G × G => v.1 * v.2 ≠ v.2 * v.1)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_not]
    exact hcomm v.1 v.2
  have eg := h1 G hoddG
  have eh := h1 H hoddH
  dsimp only at eg eh
  rw [hzero, hgood 4 2 (by decide) (by decide), hcard, ht3] at eg
  let N := (Finset.univ.filter
    (fun v : H × H => v.1 * v.2 ≠ v.2 * v.1)).card
  let a := (Finset.univ.filter (fun x : G => orderOf x = 5)).card
  let b := (Finset.univ.filter (fun x : G => orderOf x = 7)).card
  let c := (Finset.univ.filter (fun x : H => orderOf x = 5)).card
  let d := (Finset.univ.filter (fun x : H => orderOf x = 7)).card
  have hn : (Fintype.card H : ℤ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card H ≠ 0)
  have heq :
      3 * (N : ℤ) =
        18 * ((a : ℤ) - (c : ℤ)) + 8 * ((b : ℤ) - (d : ℤ)) := by
    apply mul_left_cancel₀ hn
    dsimp only [N, a, b, c, d]
    push_cast at eg
    linear_combination eg - eh
  have hab : a + b ≤ Fintype.card H := by
    rw [← hcard]
    exact orders_five_seven_bound G
  have hupper : N ≤ 6 * Fintype.card H := by
    omega
  have hlower : 4 * (Fintype.card H) ^ 2 ≤ 9 * N :=
    noncommuting_lower_bound H hoddH hnoncomm
  have hb : 4 * (Fintype.card H) ^ 2 ≤ 54 * Fintype.card H := by
    omega
  have hnp := nonabelian_not_prime H hoddH hnoncomm
  obtain ⟨h5, h7⟩ := small_odd_nonprime (Fintype.card H) hoddH hnp hb
  have ha : a = 0 := by
    have hd : ¬ 5 ∣ Fintype.card G := by
      rw [hcard]
      exact h5
    exact Finset.card_eq_zero.mpr (empty_order_filter G 5 hd)
  have hb0 : b = 0 := by
    have hd : ¬ 7 ∣ Fintype.card G := by
      rw [hcard]
      exact h7
    exact Finset.card_eq_zero.mpr (empty_order_filter G 7 hd)
  have hpos : 0 < N := by
    obtain ⟨x, y, hxy⟩ := hnoncomm
    apply Finset.card_pos.mpr
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
  omega

end OMA.R_mo_314068_R2_H1_R1
