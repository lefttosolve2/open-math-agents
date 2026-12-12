import OMAStatements.S_mo_375366

namespace OMA.S_mo_375366.Proof

open OMA.S_mo_375366

private theorem int_mul_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  Int.mul_nonneg hx hy

private theorem int_mul_pos {x y : ℤ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  Int.mul_pos hx hy

private theorem int_mul_le_mul_of_nonneg_right {a b c : ℤ} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 : 0 ≤ (b - a) * c := int_mul_nonneg (by omega) hc
  have h2 : (b - a) * c = b * c - a * c := by ring
  omega

private theorem int_mul_le_mul_nonneg {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d := by
  have h1 : 0 ≤ (b - a) * c := int_mul_nonneg (by omega) hc
  have h2 : 0 ≤ b * (d - c) := int_mul_nonneg hb (by omega)
  have h3 : (b - a) * c + b * (d - c) = b * d - a * c := by ring
  omega

private theorem sq_nonneg' (x : ℤ) : 0 ≤ x ^ 2 := by
  by_cases h : 0 ≤ x
  · have h1 := int_mul_nonneg h h
    have h2 : x ^ 2 = x * x := by ring
    omega
  · have h1 := int_mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    have h2 : x ^ 2 = (-x) * (-x) := by ring
    omega

private theorem odd_sq_ge_one (y : ℤ) : 1 ≤ (2 * y + 1) ^ 2 := by
  by_cases h : 0 ≤ y
  · have h1 : (1 : ℤ) ≤ 2 * y + 1 := by omega
    have h2 := int_mul_le_mul_nonneg h1 h1 (by decide) (by omega)
    have h3 : (2 * y + 1) ^ 2 = (2 * y + 1) * (2 * y + 1) := by ring
    omega
  · have h1 : (1 : ℤ) ≤ -(2 * y + 1) := by omega
    have h2 := int_mul_le_mul_nonneg h1 h1 (by decide) (by omega)
    have h3 : (2 * y + 1) ^ 2 = (-(2 * y + 1)) * (-(2 * y + 1)) := by ring
    omega

private theorem sq_le_sq_of_nonneg {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  have h1 := int_mul_le_mul_nonneg hxy hxy hx (by omega)
  have h2 : x ^ 2 = x * x := by ring
  have h3 : y ^ 2 = y * y := by ring
  omega

private theorem cauchy_schwarz_fin :
    ∀ (r : ℕ) (b : Fin r → ℤ), (∑ i : Fin r, b i) ^ 2 ≤ (r : ℤ) * ∑ i : Fin r, b i ^ 2
  | 0, _ => by simp
  | r + 1, b => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    set S : ℤ := ∑ i : Fin r, b i.castSucc
    set Q : ℤ := ∑ i : Fin r, b i.castSucc ^ 2
    set x : ℤ := b (Fin.last r)
    cases r with
    | zero =>
      have hS : S = 0 := by simp [S]
      have hQ : Q = 0 := by simp [Q]
      rw [hS, hQ]
      simp
    | succ r' =>
      have ih : S ^ 2 ≤ ((r' + 1 : ℕ) : ℤ) * Q := cauchy_schwarz_fin (r' + 1) (fun i => b i.castSucc)
      set m : ℤ := ((r' + 1 : ℕ) : ℤ)
      have hm : 0 < m := by omega
      have hdiff : 0 ≤ m * ((m + 1) * (Q + x ^ 2) - (S + x) ^ 2) := by
        have hid : m * ((m + 1) * (Q + x ^ 2) - (S + x) ^ 2) =
            (m + 1) * (m * Q - S ^ 2) + (S - m * x) ^ 2 := by ring
        rw [hid]
        have h1 : 0 ≤ (m + 1) * (m * Q - S ^ 2) := int_mul_nonneg (by omega) (by omega)
        have h2 : 0 ≤ (S - m * x) ^ 2 := sq_nonneg' (S - m * x)
        omega
      have hnonneg : 0 ≤ (m + 1) * (Q + x ^ 2) - (S + x) ^ 2 := by
        by_contra hlt
        have hpos : 0 < m * (-((m + 1) * (Q + x ^ 2) - (S + x) ^ 2)) :=
          int_mul_pos hm (by omega)
        have hneg : m * (-((m + 1) * (Q + x ^ 2) - (S + x) ^ 2)) =
            -(m * ((m + 1) * (Q + x ^ 2) - (S + x) ^ 2)) := by ring
        omega
      have hcast : ((r' + 1 + 1 : ℕ) : ℤ) = m + 1 := by omega
      rw [hcast]
      omega

private theorem finset_sum_le_sum {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℤ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha' : f a ≤ g a := h a (Finset.mem_insert_self a s)
    have hs' : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    omega

private theorem sum_sq_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    0 ≤ ∑ i ∈ s, f i ^ 2 := by
  have h0 : (0 : ℤ) = ∑ _i ∈ s, (0 : ℤ) := by simp
  rw [h0]
  exact finset_sum_le_sum s (fun _ => 0) (fun i => f i ^ 2) (fun i _ => sq_nonneg' (f i))

private theorem sum_sq_eq_zero_iff {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i ^ 2 = 0) → ∀ i ∈ s, f i = 0 := by
  intro hsum i hi
  have hsq : f i ^ 2 = 0 := by
    have hsplit : f i ^ 2 + ∑ j ∈ s.erase i, f j ^ 2 = 0 := by
      have := Finset.add_sum_erase s (fun j => f j ^ 2) hi
      omega
    have h1 := sq_nonneg' (f i)
    have h2 := sum_sq_nonneg (s.erase i) f
    omega
  rw [sq] at hsq
  exact mul_self_eq_zero.mp hsq

private theorem minus_one_class_nef_conic (r : ℕ) (hr1 : 1 ≤ r) (hr8 : r ≤ 8)
    (a : ℤ) (b : Fin r → ℤ)
    (hself : a ^ 2 - ∑ i : Fin r, b i ^ 2 = -1)
    (hdeg : 3 * a - ∑ i : Fin r, b i = 1) :
    0 ≤ a - b ⟨0, hr1⟩ := by
  set S : ℤ := ∑ i : Fin r, b i
  set Q : ℤ := ∑ i : Fin r, b i ^ 2
  have hQ : Q = a ^ 2 + 1 := by omega
  have hS : S = 3 * a - 1 := by omega
  have hcs : S ^ 2 ≤ (r : ℤ) * Q := cauchy_schwarz_fin r b
  have hQ_nonneg : 0 ≤ Q := sum_sq_nonneg Finset.univ b
  have hcs8 : (3 * a - 1) ^ 2 ≤ 8 * (a ^ 2 + 1) := by
    calc
      (3 * a - 1) ^ 2 = S ^ 2 := by rw [hS]
      _ ≤ (r : ℤ) * Q := hcs
      _ ≤ 8 * Q := int_mul_le_mul_of_nonneg_right (by omega) hQ_nonneg
      _ = 8 * (a ^ 2 + 1) := by rw [hQ]
  have ha_ge_neg1 : -1 ≤ a := by
    by_contra hlt
    have hpos : 0 < (-(a + 1)) * (-(a - 7)) := int_mul_pos (by omega) (by omega)
    have hquad : (-(a + 1)) * (-(a - 7)) = (3 * a - 1) ^ 2 - 8 * (a ^ 2 + 1) := by ring
    omega
  have ha_ne_neg1 : a ≠ -1 := by
    intro ha
    have hQ2 : Q = 2 := by rw [hQ, ha]; ring
    have hSm4 : S = -4 := by rw [hS, ha]; ring
    have hodd_sum : (r : ℤ) ≤ ∑ i : Fin r, (2 * b i + 1) ^ 2 := by
      have h1 : (∑ _i : Fin r, (1 : ℤ)) ≤ ∑ i : Fin r, (2 * b i + 1) ^ 2 :=
        finset_sum_le_sum Finset.univ (fun _ => 1) (fun i => (2 * b i + 1) ^ 2)
          (fun i _ => odd_sq_ge_one (b i))
      simpa using h1
    have hexpand : ∑ i : Fin r, (2 * b i + 1) ^ 2 = 4 * Q + 4 * S + (r : ℤ) := by
      have hpt : ∀ i : Fin r, (2 * b i + 1) ^ 2 = 4 * b i ^ 2 + 4 * b i + 1 := fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Q, S]
    rw [hexpand, hQ2, hSm4] at hodd_sum
    omega
  have ha_nonneg : 0 ≤ a := by omega
  set i0 : Fin r := ⟨0, hr1⟩
  have hb0_sq_le : b i0 ^ 2 ≤ Q := by
    have hsplit : b i0 ^ 2 + ∑ j ∈ Finset.univ.erase i0, b j ^ 2 = Q :=
      Finset.add_sum_erase Finset.univ (fun j => b j ^ 2) (Finset.mem_univ i0)
    have hrest := sum_sq_nonneg (Finset.univ.erase i0) b
    omega
  by_cases ha0 : a = 0
  · have hQ1 : Q = 1 := by rw [hQ, ha0]; ring
    have hSm1 : S = -1 := by rw [hS, ha0]; ring
    have hb0_le1 : b i0 ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ b i0 := by omega
      have h4 : (2 : ℤ) ^ 2 ≤ b i0 ^ 2 := sq_le_sq_of_nonneg (by decide) h2
      omega
    have hb0_ne1 : b i0 ≠ 1 := by
      intro hb1
      have hsplitQ : b i0 ^ 2 + ∑ j ∈ Finset.univ.erase i0, b j ^ 2 = Q :=
        Finset.add_sum_erase Finset.univ (fun j => b j ^ 2) (Finset.mem_univ i0)
      have hrestQ : ∑ j ∈ Finset.univ.erase i0, b j ^ 2 = 0 := by
        rw [hb1, hQ1] at hsplitQ; omega
      have hall0 : ∀ j ∈ Finset.univ.erase i0, b j = 0 :=
        sum_sq_eq_zero_iff (Finset.univ.erase i0) b hrestQ
      have hrestS : ∑ j ∈ Finset.univ.erase i0, b j = 0 :=
        Finset.sum_eq_zero hall0
      have hsplitS : b i0 + ∑ j ∈ Finset.univ.erase i0, b j = S :=
        Finset.add_sum_erase Finset.univ b (Finset.mem_univ i0)
      rw [hb1, hrestS, hSm1] at hsplitS
      omega
    omega
  · have ha1 : 1 ≤ a := by omega
    by_contra hlt
    have hle : a + 1 ≤ b i0 := by omega
    have hsq : (a + 1) ^ 2 ≤ b i0 ^ 2 := sq_le_sq_of_nonneg (by omega) hle
    have hsq_exp : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
    omega

private theorem lattice_invariants (S : DelPezzoSurface) :
    inter S (antiCan S) (antiCan S) = delPezzoDeg S ∧
    (∀ D : Pic S, 2 ∣ k3Inter S D D) ∧
    (∀ D : Pic S, antiCanDiv S ∣ inter S (antiCan S) D) ∧
    (∃ D : Pic S, inter S (antiCan S) D = antiCanDiv S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases S with
    | P2 => rfl
    | P1xP1 => rfl
    | Bl r hr1 hr8 =>
      simp [inter, antiCan, delPezzoDeg]
  · intro D
    exact ⟨inter S D D, rfl⟩
  · intro D
    cases S with
    | P2 => exact ⟨D, rfl⟩
    | P1xP1 =>
      rcases D with ⟨a, b⟩
      exact ⟨b + a, by simp [inter, antiCan, antiCanDiv]; ring⟩
    | Bl r hr1 hr8 =>
      exact one_dvd _
  · cases S with
    | P2 => exact ⟨1, rfl⟩
    | P1xP1 => exact ⟨(1, 0), rfl⟩
    | Bl r hr1 hr8 =>
      refine ⟨(0, fun i => if i = ⟨0, hr1⟩ then -1 else 0), ?_⟩
      simp [inter, antiCan, antiCanDiv]

private theorem p2_obstruction :
    (∀ D : Pic .P2, 3 ∣ inter .P2 (antiCan .P2) D) ∧
    (¬ ∃ D : Pic .P2, inter .P2 (antiCan .P2) D = 4) ∧
    (∀ D : Pic .P2, inter .P2 D D = 0 → D = picZero .P2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D
    exact ⟨D, rfl⟩
  · rintro ⟨(D : ℤ), hD⟩
    dsimp [inter, antiCan] at hD
    omega
  · intro D hD
    change D * D = 0 at hD
    exact mul_self_eq_zero.mp hD

private theorem uniform_characterization (S : DelPezzoSurface) :
    (S ≠ .P2 ↔ antiCanDiv S ∣ 4) ∧
    (S ≠ .P2 ↔ ∃ D : Pic S, inter S (antiCan S) D = 4) ∧
    (S ≠ .P2 ↔
      ∃ F : Pic S,
        F ≠ picZero S ∧
        inter S F F = 0 ∧
        inter S (antiCan S) F = 2 ∧
        k3Inter S F F = 0 ∧
        k3Inter S (antiCan S) F = 4 ∧
        (∀ L : Pic S,
          inter S L L = -1 → inter S (antiCan S) L = 1 → 0 ≤ inter S F L)) := by
  cases S with
  | P2 =>
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h; exact False.elim (h rfl)
      · intro h; simp [antiCanDiv] at h
    · constructor
      · intro h; exact False.elim (h rfl)
      · intro h; exact False.elim (p2_obstruction.2.1 h)
    · constructor
      · intro h; exact False.elim (h rfl)
      · rintro ⟨F, hne, hiso, _, _, _, _⟩
        exact False.elim (hne (p2_obstruction.2.2 F hiso))
  | P1xP1 =>
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro _; exact ⟨2, rfl⟩
      · intro _; decide
    · constructor
      · intro _; exact ⟨(2, 0), rfl⟩
      · intro _; decide
    · constructor
      · intro _
        refine ⟨(1, 0), ?_, rfl, rfl, rfl, rfl, ?_⟩
        · decide
        · rintro ⟨a, b⟩ hself _
          have h2 : 2 * (a * b) = -1 := by
            have h1 : a * b + b * a = -1 := hself
            rw [← h1]
            ring
          omega
      · intro _; decide
  | Bl r hr1 hr8 =>
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro _; exact one_dvd 4
      · intro _ h; cases h
    · constructor
      · intro _
        refine ⟨(1, fun i => if i = ⟨0, hr1⟩ then -1 else 0), ?_⟩
        simp [inter, antiCan]
      · intro _ h; cases h
    · constructor
      · intro _
        let F : Pic (.Bl r hr1 hr8) := (1, fun i => if i = ⟨0, hr1⟩ then 1 else 0)
        refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h
          have h1 := congrArg Prod.fst h
          simp [F, picZero] at h1
        · have hsum : (∑ i : Fin r, (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0) *
              (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0)) = 1 := by
            have hpt : ∀ i : Fin r,
                (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0) * (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0) =
                  if i = ⟨0, hr1⟩ then 1 else 0 := fun i => by
              by_cases hi : i = ⟨0, hr1⟩ <;> simp [hi]
            simp_rw [hpt]
            simp
          change 1 * 1 - (∑ i : Fin r, (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0) *
            (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0)) = 0
          rw [hsum]
          ring
        · change 3 * 1 - (∑ i : Fin r, 1 * (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0)) = 2
          simp
        · unfold k3Inter
          have hsum : (∑ i : Fin r, (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0) *
              (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0)) = 1 := by
            have hpt : ∀ i : Fin r,
                (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0) * (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0) =
                  if i = ⟨0, hr1⟩ then 1 else 0 := fun i => by
              by_cases hi : i = ⟨0, hr1⟩ <;> simp [hi]
            simp_rw [hpt]
            simp
          change 2 * (1 * 1 - (∑ i : Fin r, (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0) *
            (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0))) = 0
          rw [hsum]
          ring
        · unfold k3Inter
          change 2 * (3 * 1 - (∑ i : Fin r, 1 * (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0))) = 4
          simp
        · rintro ⟨a, b⟩ hself hdeg
          have hself' : a ^ 2 - ∑ i : Fin r, b i ^ 2 = -1 := by
            change a * a - ∑ i : Fin r, b i * b i = -1 at hself
            simpa only [sq] using hself
          have hdeg' : 3 * a - ∑ i : Fin r, b i = 1 := by
            change 3 * a - ∑ i : Fin r, 1 * b i = 1 at hdeg
            simpa only [one_mul] using hdeg
          have hdot : inter (.Bl r hr1 hr8) F (a, b) = a - b ⟨0, hr1⟩ := by
            change 1 * a - ∑ i : Fin r, (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0) * b i = a - b ⟨0, hr1⟩
            have hpt : ∀ i : Fin r,
                (if i = ⟨0, hr1⟩ then (1 : ℤ) else 0) * b i =
                  if i = ⟨0, hr1⟩ then b i else 0 := fun i => by
              by_cases hi : i = ⟨0, hr1⟩ <;> simp [hi]
            simp_rw [hpt]
            simp
          rw [hdot]
          exact minus_one_class_nef_conic r hr1 hr8 a b hself' hdeg'
      · intro _ h; cases h

end OMA.S_mo_375366.Proof

theorem OMA.solution : type_of% @OMA.S_mo_375366.main :=
  ⟨OMA.S_mo_375366.Proof.lattice_invariants,
   OMA.S_mo_375366.Proof.p2_obstruction,
   OMA.S_mo_375366.Proof.uniform_characterization⟩
