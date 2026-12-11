import OMAStatements.S_oeis_a401478

namespace OMA.R_oeis_a401478_R1

open OMA.S_oeis_a401478
open scoped Pointwise

private theorem six_powers {p : ℕ} (hp : p.Prime) (z : ZMod p) :
    ∃ l : List (ZMod p), l.length = 6 ∧ (l.map (· ^ 6)).sum = z := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let D : Finset (ZMod p) := Finset.univ.erase 0
  let S := D.image (· ^ 6)
  let W := insert 0 S
  have hD : D.card = p - 1 := by
    simp [D, Finset.card_erase_of_mem, ZMod.card]
  have hS : p - 1 ≤ S.card * 6 := by
    rw [← hD, Finset.card_eq_sum_card_image (· ^ 6) D]
    change (∑ b ∈ S, (D.filter fun x => x ^ 6 = b).card) ≤ S.card * 6
    calc
      _ ≤ ∑ _b ∈ S, 6 := by
        apply Finset.sum_le_sum
        intro b _
        let P : Polynomial (ZMod p) := Polynomial.X ^ 6 - Polynomial.C b
        have hP : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide) b
        have hsub : D.filter (fun x => x ^ 6 = b) ⊆ P.roots.toFinset := by
          intro x hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
          simp [P, Polynomial.IsRoot, (Finset.mem_filter.mp hx).2]
        exact (Finset.card_le_card hsub).trans
          ((Multiset.toFinset_card_le P.roots).trans
            (Polynomial.card_roots_X_pow_sub_C (by decide) b))
      _ = S.card * 6 := by simp
  have hnz : (0 : ZMod p) ∉ S := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    exact (pow_ne_zero 6 (Finset.mem_erase.mp hx).1) he
  have hW : W.card = S.card + 1 := Finset.card_insert_of_notMem hnz
  have hwNonempty : W.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hwPower (x : ZMod p) (hx : x ∈ W) : ∃ u : ZMod p, u ^ 6 = x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨0, by simp⟩
    · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
      exact ⟨u, hu⟩
  let A : ℕ → Finset (ZMod p) := fun k =>
    Nat.rec {0} (fun _ t => t + W) k
  have hA0 : ∀ k, (0 : ZMod p) ∈ A k := by
    intro k
    induction k with
    | zero => simp [A]
    | succ k ih =>
      change (0 : ZMod p) ∈ A k + W
      exact Finset.mem_add.mpr ⟨0, ih, 0, Finset.mem_insert_self _ _, zero_add _⟩
  have hAcard : ∀ k, min p (k * S.card + 1) ≤ (A k).card := by
    intro k
    induction k with
    | zero => simp [A]
    | succ k ih =>
      have hCD := ZMod.cauchy_davenport hp ⟨0, hA0 k⟩ hwNonempty
      change min p ((A k).card + W.card - 1) ≤ (A (k + 1)).card at hCD
      rw [hW] at hCD
      by_cases h : k * S.card + 1 ≤ p
      · rw [min_eq_right h] at ih
        apply le_trans (min_le_min_left p _) hCD
        rw [Nat.succ_mul]
        omega
      · rw [min_eq_left (by omega)] at ih
        have hmin : p ≤ min p ((A k).card + (S.card + 1) - 1) :=
          Nat.le_min.mpr ⟨le_rfl, by omega⟩
        exact (Nat.min_le_left _ _).trans (hmin.trans hCD)
  have hfull : A 6 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card]
    have h := hAcard 6
    rw [min_eq_left (by omega)] at h
    exact le_antisymm (by simpa [ZMod.card] using Finset.card_le_univ (A 6)) h
  have hlist : ∀ k (x : ZMod p), x ∈ A k →
      ∃ l : List (ZMod p), l.length = k ∧ (l.map (· ^ 6)).sum = x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have : x = 0 := by simpa [A] using hx
      exact ⟨[], rfl, this.symm⟩
    | succ k ih =>
      intro x hx
      change x ∈ A k + W at hx
      obtain ⟨y, hy, w, hw, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨u, hu⟩ := hwPower w hw
      obtain ⟨l, hl, hs⟩ := ih y hy
      exact ⟨u :: l, by simp [hl], by simp [hu, hs, add_comm]⟩
  exact hlist 6 z (hfull ▸ Finset.mem_univ z)

private theorem power_expansion (x d : ℤ) {e : ℕ} (he : e = 6 ∨ e = 7) :
    ∃ r : ℤ, (x + d) ^ e = x ^ e + d * ((e : ℤ) * x ^ (e - 1)) + d ^ 2 * r := by
  rcases he with rfl | rfl
  · refine ⟨15*x^4 + 20*x^3*d + 15*x^2*d^2 + 6*x*d^3 + d^4, ?_⟩
    norm_num
    ring
  · refine ⟨21*x^5 + 35*x^4*d + 35*x^3*d^2 + 21*x^2*d^3 + 7*x*d^4 + d^5, ?_⟩
    norm_num
    ring

private theorem lift_power {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e = 6 ∨ e = 7)
    {u v : ℤ} (hbase : u ^ e ≡ v [ZMOD (p : ℤ)])
    (hder : (e : ZMod p) * (u : ZMod p) ^ (e - 1) ≠ 0) (k : ℕ) :
    ∃ x : ℤ, (x ≡ u [ZMOD (p : ℤ)]) ∧ (x ^ e ≡ v [ZMOD (p : ℤ) ^ (k + 1)]) := by
  let : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => exact ⟨u, Int.ModEq.rfl, by simpa using hbase⟩
  | succ k ih =>
    obtain ⟨x, hxu, hxv⟩ := ih
    let m := (p : ℤ) ^ (k + 1)
    let d := (e : ℤ) * x ^ (e - 1)
    have hm : (p : ℤ) ∣ m := by
      dsimp [m]
      exact dvd_pow_self _ (Nat.succ_ne_zero _)
    have hxd : (d : ZMod p) ≠ 0 := by
      have hcast := (ZMod.intCast_eq_intCast_iff x u p).2 hxu
      simpa [d, hcast] using hder
    obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hxv
    let t : ℤ := ((w : ZMod p) / (d : ZMod p)).val
    have ht : ((t * d : ℤ) : ZMod p) = (w : ZMod p) := by
      simp [t, div_mul_cancel₀ _ hxd]
    obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ p).mp ht)
    obtain ⟨a, ha⟩ := hm
    obtain ⟨r, hr⟩ := power_expansion x (m * t) he
    refine ⟨x + m * t, ?_, ?_⟩
    · apply (Int.modEq_iff_dvd.mpr ?_).trans hxu
      exact ⟨-(a * t), by rw [ha]; ring⟩
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨b - a * t ^ 2 * r, ?_⟩
      change v - (x + m * t) ^ e = m * (p : ℤ) * (b - a * t ^ 2 * r)
      have hr' : (x + m * t) ^ e = x ^ e + (m * t) * d + (m * t) ^ 2 * r := hr
      rw [hr']
      calc
        _ = (v - x ^ e) - m * (t * d) - (m * t) ^ 2 * r := by ring
        _ = m * (w - t * d) - m * (m * t ^ 2 * r) := by rw [hw]; ring
        _ = _ := by rw [hb, ha]; ring

private def mixedSum (l : List ℕ) (v : ℕ) : ℕ := (l.map (· ^ 6)).sum + v ^ 7

private def LocallyRepresentable (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ l : List ℕ, l.length = 6 ∧
    ∃ v : ℕ, Nat.ModEq (p ^ k) (mixedSum l v) n

private theorem local_representation (n : ℕ) : LocallyRepresentable n := by
  intro p hp k
  let : Fact p.Prime := ⟨hp⟩
  cases k with
  | zero =>
    exact ⟨List.replicate 6 0, by simp, 0, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ k =>
    let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    by_cases h7 : p = 7
    · subst p
      let v := if n % 7 = 0 then 1 else 0
      let i := if n % 7 = 0 then 5 else n % 7 - 1
      have hi : i ≤ 5 := by
        have h := Nat.mod_lt n (by decide : 0 < 7)
        dsimp [i]
        split <;> omega
      let rest := List.replicate i (1 : ℕ) ++ List.replicate (5 - i) 0
      have hrlen : rest.length = 5 := by simp [rest]; omega
      have hsum : (rest.map (· ^ 6)).sum = i := by simp [rest]
      have hmod : Nat.ModEq 7 (1 + i + v ^ 7) n := by
        by_cases h : n % 7 = 0
        · simp [i, v, h, Nat.ModEq]
        · simp [i, v, h, Nat.ModEq]
          omega
      have hbase : (1 : ℤ) ^ 6 ≡ (n : ℤ) - (i + v ^ 7 : ℕ) [ZMOD 7] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ 7).mp
        have h := (ZMod.natCast_eq_natCast_iff _ _ 7).2 hmod
        push_cast at h ⊢
        norm_num at h ⊢
        linear_combination h
      have hder : ((6 : ℕ) : ZMod 7) * ((1 : ℤ) : ZMod 7) ^ (6 - 1 : ℕ) ≠ 0 := by
        simp only [Int.cast_one, one_pow, mul_one]
        exact fun h => (by decide : ¬ 7 ∣ 6) ((ZMod.natCast_eq_zero_iff 6 7).mp h)
      obtain ⟨x, _, hx⟩ := lift_power (by decide : Nat.Prime 7) (Or.inl rfl) hbase hder k
      refine ⟨(x : ZMod (7 ^ (k + 1))).val :: rest, by simp [hrlen], v, ?_⟩
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have h := (ZMod.intCast_eq_intCast_iff _ _ (7 ^ (k + 1))).2 (by exact_mod_cast hx)
      simp [mixedSum, hsum, Nat.cast_add, Nat.cast_pow]
      push_cast at h
      linear_combination h
    · obtain ⟨l, hl, hs⟩ := six_powers hp ((n : ZMod p) - 1)
      let L := l.map ZMod.val
      let s := (L.map (· ^ 6)).sum
      have hL : (s : ZMod p) = (n : ZMod p) - 1 := by
        rw [← hs]
        simp [s, L, Nat.cast_list_sum, List.map_map, Function.comp_def]
      have hbase : (1 : ℤ) ^ 7 ≡ (n : ℤ) - (s : ℤ) [ZMOD (p : ℤ)] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
        push_cast
        simp [hL]
      have hder : ((7 : ℕ) : ZMod p) * ((1 : ℤ) : ZMod p) ^ (7 - 1 : ℕ) ≠ 0 := by
        simp only [Int.cast_one, one_pow, mul_one]
        intro h
        have hd := (ZMod.natCast_eq_zero_iff 7 p).mp h
        exact h7 ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd |>.resolve_left hp.ne_one)
      obtain ⟨x, _, hx⟩ := lift_power hp (Or.inr rfl) hbase hder k
      refine ⟨L, by simpa [L] using hl, (x : ZMod (p ^ (k + 1))).val, ?_⟩
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have h := (ZMod.intCast_eq_intCast_iff _ _ (p ^ (k + 1))).2 (by exact_mod_cast hx)
      simp [mixedSum, ← show s = (L.map (· ^ 6)).sum from rfl, Nat.cast_add, Nat.cast_pow]
      push_cast at h
      linear_combination h

private theorem full_pow {x k : ℕ} (h : 6 ≤ k) (hx : 0 < x) : IsFull 6 (x ^ k) := by
  refine ⟨pow_pos hx _, fun p hp hd => ?_⟩
  exact (pow_dvd_pow _ h).trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _)

private theorem representation_to_full {n : ℕ} (l : List ℕ) (v : ℕ)
    (hl : l.length = 6) (hs : mixedSum l v = n) :
    ∃ L : List ℕ, L.length ≤ 7 ∧ (∀ x ∈ L, IsFull 6 x) ∧ L.sum = n := by
  let raw := (l.map (· ^ 6)) ++ [v ^ 7]
  let L := raw.filter (0 < ·)
  refine ⟨L, ?_, ?_, ?_⟩
  · exact (List.length_filter_le _ _).trans (by simp [raw, hl])
  · intro x hx
    have hx' := List.mem_filter.mp hx
    have hpos : 0 < x := by simpa using hx'.2
    rcases List.mem_append.mp hx'.1 with hm | hm
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hm
      exact full_pow (by decide) (Nat.pos_of_ne_zero fun h => (Nat.ne_of_gt hpos) (by simp [h]))
    · have he : x = v ^ 7 := by simpa using hm
      subst x
      exact full_pow (by decide) (Nat.pos_of_ne_zero fun h => (Nat.ne_of_gt hpos) (by simp [h]))
  · have hkeep : ∀ xs : List ℕ, (xs.filter (0 < ·)).sum = xs.sum := by
      intro xs
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        by_cases hy : 0 < y
        · simp [hy, ih]
        · have : y = 0 := by omega
          simp [this, ih]
    rw [show L.sum = raw.sum from hkeep raw]
    simpa [raw, mixedSum] using hs

/-- Eventual local-to-global principle for mixed powers away from multiples of seven. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ¬ 7 ∣ n → LocallyRepresentable n →
    ∃ l : List ℕ, l.length = 6 ∧ ∃ v : ℕ, mixedSum l v = n

/-- Eventual local-to-global principle for mixed powers on multiples of seven. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 7 ∣ n → LocallyRepresentable n →
    ∃ l : List ℕ, l.length = 6 ∧ ∃ v : ℕ, mixedSum l v = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401478.main := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine (Set.finite_lt_nat (max N₁ N₂)).subset ?_
  intro n hn
  change ¬ (∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, IsFull 6 x) ∧ l.sum = n) at hn
  change n < max N₁ N₂
  by_contra! h
  have hlocal := local_representation n
  obtain ⟨l, hl, v, hs⟩ := if hd : 7 ∣ n then h₂ n ((le_max_right _ _).trans h) hd hlocal
    else h₁ n ((le_max_left _ _).trans h) hd hlocal
  exact hn (representation_to_full l v hl hs)

end OMA.R_oeis_a401478_R1
