import OMAStatements.S_oeis_a297442
import Mathlib

namespace OMA.P_oeis_a297442

open OMA.S_oeis_a297442

/-! ## Part 1: Basic properties of `variation` (ternary up-variation) -/

private lemma variation_zero : variation 0 = 0 := by
  simp [variation]

private lemma variation_lt_three {d : ℕ} (hd : d < 3) : variation d = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · exact variation_zero
  · have hdig : Nat.digits 3 d = [d] := Nat.digits_of_lt 3 d hd0.ne' hd
    simp [variation, hdig]

private lemma digits_three_eq {x d : ℕ} (hx : 0 < x) (hd : d < 3) :
    Nat.digits 3 (3 * x + d) = d :: Nat.digits 3 x := by
  have h := Nat.digits_add 3 (by decide : 1 < 3) d x hd (Or.inr hx.ne')
  simpa [mul_comm 3 x, add_comm d] using h

private lemma digits_three_head_eq {x : ℕ} (hx : 0 < x) :
    ∃ ds, Nat.digits 3 x = (x % 3) :: ds := by
  have h1 : x = 3 * (x / 3) + x % 3 := by omega
  rcases Nat.eq_zero_or_pos (x / 3) with hq | hq
  · have hx3 : x < 3 := by omega
    refine ⟨[], ?_⟩
    rw [Nat.digits_of_lt 3 x hx.ne' hx3, Nat.mod_eq_of_lt hx3]
  · refine ⟨Nat.digits 3 (x / 3), ?_⟩
    conv_lhs => rw [h1]
    exact digits_three_eq hq (Nat.mod_lt x (by decide))

private lemma variation_step {x d : ℕ} (hx : 0 < x) (hd : d < 3) :
    variation (3 * x + d) = variation x + (d - x % 3) := by
  obtain ⟨ds, hds⟩ := digits_three_head_eq hx
  have hdig : Nat.digits 3 (3 * x + d) = d :: (x % 3) :: ds := by
    rw [digits_three_eq hx hd, hds]
  simp only [variation, hdig, List.tail_cons, List.zipWith_cons_cons, List.sum_cons, hds]
  omega

private lemma variation_mul_three {x : ℕ} (hx : 0 < x) :
    variation (3 * x) = variation x := by
  have h := variation_step hx (d := 0) (by decide)
  simpa using h

private lemma variation_nine_add_two {x : ℕ} (hx : 0 < x) :
    variation (9 * x + 2) = variation x + 2 := by
  have h1 : 9 * x + 2 = 3 * (3 * x) + 2 := by ring
  rw [h1, variation_step (by omega : 0 < 3 * x) (by decide), variation_mul_three hx]
  have hmod : (3 * x) % 3 = 0 := by omega
  rw [hmod]

private lemma variation_decomp {y r : ℕ} (hr : 1 ≤ r) (hv : variation y = r + 2) :
    (∃ q : ℕ, 0 < q ∧ variation q = r ∧ y = 9 * q + 2) ∨
    (variation (y / 3) ≥ r + 1 ∧ (variation (y / 3) = r + 1 → (y / 3) % 3 ≤ 1)) := by
  have hq_pos : 0 < y / 3 := by
    by_contra hq0
    have hy3 : y < 3 := by omega
    rw [variation_lt_three hy3] at hv
    omega
  have hy : y = 3 * (y / 3) + y % 3 := by omega
  have hv' := hv
  conv_lhs at hv' => rw [hy]
  rw [variation_step hq_pos (Nat.mod_lt y (by decide))] at hv'
  by_cases hfull : y % 3 - (y / 3) % 3 = 2
  · left
    have hmod3 : (y / 3) % 3 = 0 := by omega
    have hymod : y % 3 = 2 := by omega
    have hvt : variation (y / 3) = r := by omega
    set q := (y / 3) / 3
    have hq_gt0 : 0 < q := by
      by_contra hq0
      have ht3 : y / 3 < 3 := by omega
      rw [variation_lt_three ht3] at hvt
      omega
    have ht_eq : y / 3 = 3 * q := by omega
    have hq_var : variation q = r := by
      have hm := variation_mul_three hq_gt0
      rw [← ht_eq, hvt] at hm
      exact hm.symm
    refine ⟨q, hq_gt0, hq_var, ?_⟩
    omega
  · right
    have hlt2 : y % 3 - (y / 3) % 3 ≤ 1 := by omega
    have hmod_lt : y % 3 < 3 := Nat.mod_lt y (by decide)
    constructor
    · omega
    · intro hvt
      omega

/-! ## Part 2: Cutoff sequence `U r` and prefix invariants -/

private def U : ℕ → ℕ
  | 0 => 0
  | 1 => 10
  | r + 2 => if (r + 1) % 2 = 1 then 3 * U (r + 1) + 3 else 3 * U (r + 1) + 1

private lemma U_odd_succ (r : ℕ) (hr : 1 ≤ r) (ho : r % 2 = 1) :
    U (r + 1) = 3 * U r + 3 := by
  cases r with
  | zero => omega
  | succ r' =>
    simp only [U, show (r' + 1) % 2 = 1 from ho]
    rfl

private lemma U_even_succ (r : ℕ) (hr : 1 ≤ r) (he : r % 2 = 0) :
    U (r + 1) = 3 * U r + 1 := by
  cases r with
  | zero => omega
  | succ r' =>
    simp only [U, show (r' + 1) % 2 = 0 from he]
    rw [if_neg (by decide)]

private lemma U_props :
    ∀ r : ℕ, 1 ≤ r →
      0 < U r ∧
      U r % 3 = (if r % 2 = 0 then 0 else 1) ∧
      variation (U r) = r
  | 0, hr => by omega
  | 1, _ => by
    refine ⟨by decide, by decide, ?_⟩
    have hv : variation 10 = 1 := by decide
    simpa [U] using hv
  | r + 2, _ => by
    have ih := U_props (r + 1) (by omega)
    rcases Nat.mod_two_eq_zero_or_one (r + 1) with he | ho
    · have ho2 : (r + 2) % 2 = 1 := by omega
      have hU : U (r + 2) = 3 * U (r + 1) + 1 := U_even_succ (r + 1) (by omega) he
      have hm : U (r + 1) % 3 = 0 := by simpa [he] using ih.2.1
      refine ⟨by rw [hU]; omega, ?_, ?_⟩
      · rw [if_neg (by omega : ¬ (r + 2) % 2 = 0), hU]
        exact Nat.mul_add_mod_self_left 3 (U (r + 1)) 1
      · rw [hU, variation_step ih.1 (d := 1) (by decide), ih.2.2, hm]
    · have he2 : (r + 2) % 2 = 0 := by omega
      have hU : U (r + 2) = 3 * U (r + 1) + 3 := U_odd_succ (r + 1) (by omega) ho
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · have hU2 : U 2 = 33 := by decide
        have hv2 : variation 33 = 2 := by decide
        refine ⟨by decide, ?_, ?_⟩
        · simp [hU2]
        · simpa [hU2] using hv2
      · have he_r : r % 2 = 0 := by omega
        have ih_r := U_props r hr0
        have hU1 : U (r + 1) = 3 * U r + 1 := U_even_succ r hr0 he_r
        have hm_r : U r % 3 = 0 := by simpa [he_r] using ih_r.2.1
        refine ⟨by rw [hU]; omega, ?_, ?_⟩
        · rw [if_pos he2, hU]
          omega
        · have hrew : U (r + 2) = 3 * (3 * U r + 2) := by rw [hU, hU1]; ring
          rw [hrew, variation_mul_three (by have := ih_r.1; omega),
            variation_step ih_r.1 (d := 2) (by decide), hm_r, ih_r.2.2]

private lemma prefix_bound :
    ∀ r : ℕ, 1 ≤ r → ∀ x : ℕ, x < U r →
      variation x ≤ r ∧ (variation x = r → x % 3 = 2)
  | 0, hr, _, _ => by omega
  | 1, _, x, hx => by
    have hx10 : x < 10 := hx
    interval_cases x <;> decide
  | r + 2, _, x, hx => by
    have ih := prefix_bound (r + 1) (by omega)
    set q := x / 3
    set d := x % 3
    have hd3 : d < 3 := Nat.mod_lt x (by decide)
    rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
    · have hx3 : x < 3 := by omega
      rw [variation_lt_three hx3]
      exact ⟨by omega, fun h => by omega⟩
    · have hstep : variation x = variation q + (d - q % 3) := by
        have hx_eq : x = 3 * q + d := by omega
        conv_lhs => rw [hx_eq]
        exact variation_step hq_pos hd3
      rcases Nat.mod_two_eq_zero_or_one (r + 1) with he | ho
      · have hU : U (r + 2) = 3 * U (r + 1) + 1 := U_even_succ (r + 1) (by omega) he
        rcases lt_or_ge q (U (r + 1)) with hq1 | hq_ge
        · obtain ⟨hql, hqm⟩ := ih q hq1
          by_cases hqr : variation q = r + 1
          · have hq2 : q % 3 = 2 := hqm hqr
            rw [hstep, hqr, hq2]
            exact ⟨by omega, fun h => by omega⟩
          · have hq_le : variation q ≤ r := by omega
            constructor
            · omega
            · intro hveq
              have hd2 : d = 2 := by omega
              omega
        · have hq_eq : q = U (r + 1) := by omega
          have hd0 : d = 0 := by omega
          have hUp := U_props (r + 1) (by omega)
          rw [hstep, hq_eq, hd0, hUp.2.2]
          exact ⟨by omega, fun h => by omega⟩
      · have hU : U (r + 2) = 3 * U (r + 1) + 3 := U_odd_succ (r + 1) (by omega) ho
        rcases lt_or_ge q (U (r + 1)) with hq1 | hq_ge
        · obtain ⟨hql, hqm⟩ := ih q hq1
          by_cases hqr : variation q = r + 1
          · have hq2 : q % 3 = 2 := hqm hqr
            rw [hstep, hqr, hq2]
            exact ⟨by omega, fun h => by omega⟩
          · have hq_le : variation q ≤ r := by omega
            constructor
            · omega
            · intro hveq
              have hd2 : d = 2 := by omega
              omega
        · have hq_eq : q = U (r + 1) := by omega
          have hUp := U_props (r + 1) (by omega)
          have hm : q % 3 = 1 := by rw [hq_eq, hUp.2.1, if_neg (by omega)]
          have hqv : variation q = r + 1 := by rw [hq_eq, hUp.2.2]
          rw [hstep, hqv, hm]
          constructor
          · omega
          · intro hveq
            have hd2 : d = 2 := by omega
            omega

private lemma U_lt_three_mul_succ {r : ℕ} (hr : 1 ≤ r) : 3 * U r ≤ U (r + 1) := by
  rcases Nat.mod_two_eq_zero_or_one r with he | ho
  · rw [U_even_succ r hr he]; omega
  · rw [U_odd_succ r hr ho]; omega

private lemma prefix_bijection {r : ℕ} (hr : 1 ≤ r) {y : ℕ} (hy : y < 9 * U r) :
    (0 < y ∧ variation y = r + 2) ↔
    ∃ x : ℕ, x < U r ∧ 0 < x ∧ variation x = r ∧ y = 9 * x + 2 := by
  constructor
  · rintro ⟨_, hvy⟩
    rcases variation_decomp hr hvy with ⟨q, hq0, hqv, rfl⟩ | ⟨hge, hmod⟩
    · exact ⟨q, by omega, hq0, hqv, rfl⟩
    · exfalso
      have hy3 : y / 3 < U (r + 1) := by
        have h3 := U_lt_three_mul_succ hr
        omega
      obtain ⟨hle, heq⟩ := prefix_bound (r + 1) (by omega) (y / 3) hy3
      have hv_eq : variation (y / 3) = r + 1 := by omega
      have h2 := heq hv_eq
      have h1 := hmod hv_eq
      omega
  · rintro ⟨x, _, hx0, hxv, rfl⟩
    refine ⟨by omega, ?_⟩
    rw [variation_nine_add_two hx0, hxv]

private lemma U_lt_step {r : ℕ} (hr : 1 ≤ r) : 9 * U r + 2 < U (r + 2) := by
  rcases Nat.mod_two_eq_zero_or_one r with he | ho
  · have ho1 : (r + 1) % 2 = 1 := by omega
    rw [U_odd_succ (r + 1) (by omega) ho1, U_even_succ r hr he]
    omega
  · have he1 : (r + 1) % 2 = 0 := by omega
    rw [U_even_succ (r + 1) (by omega) he1, U_odd_succ r hr ho]
    omega

/-! ## Part 3: Count growth below `U r` and existence/uniqueness of `IsEntry` -/

private def countPrefix (r : ℕ) : ℕ :=
  ((Finset.range (U r)).filter (fun x => 0 < x ∧ variation x = r)).card

private lemma countPrefix_ge_one_1 : 1 ≤ countPrefix 1 := by
  have hmem : 5 ∈ (Finset.range (U 1)).filter (fun x => 0 < x ∧ variation x = 1) := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by decide, by decide, by decide⟩
  exact Finset.card_pos.mpr ⟨5, hmem⟩

private lemma countPrefix_ge_two_2 : 2 ≤ countPrefix 2 := by
  have h1 : 11 ∈ (Finset.range (U 2)).filter (fun x => 0 < x ∧ variation x = 2) := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by decide, by decide, by decide⟩
  have h2 : 20 ∈ (Finset.range (U 2)).filter (fun x => 0 < x ∧ variation x = 2) := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by decide, by decide, by decide⟩
  have hsub : ({11, 20} : Finset ℕ) ⊆
      (Finset.range (U 2)).filter (fun x => 0 < x ∧ variation x = 2) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  simpa [countPrefix] using hcard

private lemma countPrefix_step {r : ℕ} (hr : 1 ≤ r) :
    countPrefix r + 1 ≤ countPrefix (r + 2) := by
  let S := (Finset.range (U r)).filter (fun x => 0 < x ∧ variation x = r)
  let S_img := S.image (fun x => 9 * x + 2)
  have hcard_img : S_img.card = countPrefix r := by
    refine Finset.card_image_of_injective S fun x₁ x₂ h => by omega
  have hsub_lt : ∀ y ∈ S_img, y < 9 * U r := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxU : x < U r := (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
    omega
  have hU_lt := U_lt_step hr
  have hUp := U_props r hr
  let w := 9 * U r + 2
  have hw_lt : w < U (r + 2) := hU_lt
  have hw_pos : 0 < w := by omega
  have hw_var : variation w = r + 2 := by
    dsimp [w]
    rw [variation_nine_add_two hUp.1, hUp.2.2]
  have hw_not : w ∉ S_img := fun hm => by
    have := hsub_lt w hm
    dsimp [w] at this
    omega
  have hsub : insert w S_img ⊆
      (Finset.range (U (r + 2))).filter (fun y => 0 < y ∧ variation y = r + 2) := by
    intro y hy
    simp only [Finset.mem_insert] at hy
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hy with rfl | hy_img
    · exact ⟨hw_lt, hw_pos, hw_var⟩
    · rcases Finset.mem_image.mp hy_img with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_filter.mp hx
      have hxU : x < U r := Finset.mem_range.mp hx'.1
      have hyU : 9 * x + 2 < U (r + 2) := by omega
      exact ⟨hyU, by omega, by rw [variation_nine_add_two hx'.2.1, hx'.2.2]⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hw_not, hcard_img] at hle
  exact hle

private lemma countPrefix_gt {k n : ℕ} (hn : 2 * k + 1 ≤ n) : k < countPrefix n := by
  have heven_odd : ∀ m : ℕ, m < countPrefix (2 * m + 1) ∧ m < countPrefix (2 * m + 2) := by
    intro m
    induction m with
    | zero =>
      have h2 := countPrefix_ge_two_2
      exact ⟨countPrefix_ge_one_1, by simpa using lt_of_lt_of_le (by decide) h2⟩
    | succ m ih =>
      have h1 := countPrefix_step (by omega : 1 ≤ 2 * m + 1)
      have h2 := countPrefix_step (by omega : 1 ≤ 2 * m + 2)
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring,
        show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring]
      exact ⟨by omega, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * m + 2 := ⟨n / 2 - 1, by omega⟩
    exact lt_of_le_of_lt (by omega : k ≤ m) (heven_odd m).2
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    exact lt_of_le_of_lt (by omega : k ≤ m) (heven_odd m).1

private lemma filter_range_card_eq_length (N : ℕ) (P : ℕ → Bool) :
    ((List.range N).filter (fun y => P y)).length =
      ((Finset.range N).filter (fun y => P y = true)).card := by
  have hnd : ((List.range N).filter (fun y => P y)).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range]

private lemma exists_kth_in_range (P : ℕ → Prop) [DecidablePred P] :
    ∀ B k : ℕ, k + 1 ≤ ((Finset.range B).filter P).card →
      ∃ x < B, P x ∧ ((Finset.range x).filter P).card = k
  | 0, k, h => by simp at h
  | B + 1, k, h => by
    by_cases hB : k + 1 ≤ ((Finset.range B).filter P).card
    · obtain ⟨x, hxB, hxP, hxcard⟩ := exists_kth_in_range P B k hB
      exact ⟨x, by omega, hxP, hxcard⟩
    · have hle : ((Finset.range B).filter P).card ≤ k := by omega
      have hsplit : (Finset.range (B + 1)).filter P =
          if P B then insert B ((Finset.range B).filter P) else (Finset.range B).filter P := by
        rw [Finset.range_add_one, Finset.filter_insert]
      rw [hsplit] at h
      split_ifs at h with hPB
      · have hnot : B ∉ (Finset.range B).filter P := fun hm => by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          omega
        rw [Finset.card_insert_of_notMem hnot] at h
        exact ⟨B, by omega, hPB, by omega⟩
      · omega

private def repunit3 : ℕ → ℕ
  | 0 => 1
  | j + 1 => 3 * repunit3 j + 1

private lemma repunit3_props (j : ℕ) :
    0 < repunit3 j ∧ repunit3 j % 3 = 1 ∧ variation (repunit3 j) = 0 := by
  induction j with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ j ih =>
    refine ⟨by simp [repunit3], by simp [repunit3], ?_⟩
    rw [repunit3, variation_step ih.1 (d := 1) (by decide), ih.2.1, ih.2.2]

private lemma repunit3_strictMono : StrictMono repunit3 := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  simp only [repunit3]
  have := (repunit3_props j).1
  omega

private lemma exists_isEntry (r k : ℕ) : ∃ x : ℕ, IsEntry r k x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · let B := repunit3 (k + 1)
    have hsub : (Finset.range (k + 1)).image repunit3 ⊆
        (Finset.range B).filter (fun y => 0 < y ∧ variation y = 0) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hj_lt : j < k + 1 := Finset.mem_range.mp hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨repunit3_strictMono hj_lt, (repunit3_props j).1, (repunit3_props j).2.2⟩
    have hcard_ge : k + 1 ≤ ((Finset.range B).filter (fun y => 0 < y ∧ variation y = 0)).card := by
      have hci := Finset.card_image_of_injective (Finset.range (k + 1)) repunit3_strictMono.injective
      rw [Finset.card_range] at hci
      exact hci ▸ Finset.card_le_card hsub
    obtain ⟨x, _, hx_P, hx_card⟩ :=
      exists_kth_in_range (fun y => 0 < y ∧ variation y = 0) B k hcard_ge
    refine ⟨x, hx_P.1, hx_P.2, ?_⟩
    rw [filter_range_card_eq_length]
    simpa [decide_eq_true_eq] using hx_card
  · have hUp := U_props r hr
    let f : ℕ → ℕ := fun j => 3 ^ j * U r
    have hf_prop : ∀ j : ℕ, 0 < f j ∧ variation (f j) = r := by
      intro j
      induction j with
      | zero => simpa [f] using ⟨hUp.1, hUp.2.2⟩
      | succ j ih =>
        refine ⟨by have := hUp.1; dsimp only [f]; positivity, ?_⟩
        have heq : f (j + 1) = 3 * f j := by simp [f, pow_succ']; ring
        rw [heq, variation_mul_three ih.1, ih.2]
    have hf_strictMono : StrictMono f := by
      intro i j hij
      dsimp only [f]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by decide) hij) hUp.1
    let B := f (k + 1)
    have hsub : (Finset.range (k + 1)).image f ⊆
        (Finset.range B).filter (fun y => 0 < y ∧ variation y = r) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hj_lt : j < k + 1 := Finset.mem_range.mp hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hf_strictMono hj_lt, (hf_prop j).1, (hf_prop j).2⟩
    have hcard_ge : k + 1 ≤ ((Finset.range B).filter (fun y => 0 < y ∧ variation y = r)).card := by
      have hci := Finset.card_image_of_injective (Finset.range (k + 1)) hf_strictMono.injective
      rw [Finset.card_range] at hci
      exact hci ▸ Finset.card_le_card hsub
    obtain ⟨x, _, hx_P, hx_card⟩ :=
      exists_kth_in_range (fun y => 0 < y ∧ variation y = r) B k hcard_ge
    refine ⟨x, hx_P.1, hx_P.2, ?_⟩
    rw [filter_range_card_eq_length]
    simpa [decide_eq_true_eq] using hx_card

private lemma isEntry_unique {r k x₁ x₂ : ℕ}
    (h1 : IsEntry r k x₁) (h2 : IsEntry r k x₂) : x₁ = x₂ := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exfalso
    have hc1 := h1.2.2
    have hc2 := h2.2.2
    rw [filter_range_card_eq_length] at hc1 hc2
    have hsub : insert x₁ ((Finset.range x₁).filter (fun y => decide (0 < y ∧ variation y = r) = true)) ⊆
        (Finset.range x₂).filter (fun y => decide (0 < y ∧ variation y = r) = true) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hz ⊢
      rcases hz with rfl | ⟨hz1, hz0, hzv⟩
      · exact ⟨hlt, h1.1, h1.2.1⟩
      · exact ⟨lt_trans hz1 hlt, hz0, hzv⟩
    have hnot : x₁ ∉ (Finset.range x₁).filter (fun y => decide (0 < y ∧ variation y = r) = true) := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hc1, hc2] at hcard
    omega
  · rfl
  · exfalso
    have hc1 := h1.2.2
    have hc2 := h2.2.2
    rw [filter_range_card_eq_length] at hc1 hc2
    have hsub : insert x₂ ((Finset.range x₂).filter (fun y => decide (0 < y ∧ variation y = r) = true)) ⊆
        (Finset.range x₁).filter (fun y => decide (0 < y ∧ variation y = r) = true) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hz ⊢
      rcases hz with rfl | ⟨hz2, hz0, hzv⟩
      · exact ⟨hgt, h2.1, h2.2.1⟩
      · exact ⟨lt_trans hz2 hgt, hz0, hzv⟩
    have hnot : x₂ ∉ (Finset.range x₂).filter (fun y => decide (0 < y ∧ variation y = r) = true) := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hc1, hc2] at hcard
    omega

private lemma lt_U_of_isEntry {r k x : ℕ} (hk : k < countPrefix r) (hx : IsEntry r k x) :
    x < U r := by
  by_contra hge
  have hUx : U r ≤ x := by omega
  have hsub : (Finset.range (U r)).filter (fun y => 0 < y ∧ variation y = r) ⊆
      (Finset.range x).filter (fun y => decide (0 < y ∧ variation y = r) = true) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hy ⊢
    exact ⟨lt_of_lt_of_le hy.1 hUx, hy.2⟩
  have hcard := Finset.card_le_card hsub
  have hc := hx.2.2
  rw [filter_range_card_eq_length] at hc
  dsimp only [countPrefix] at hk
  omega

private lemma isEntry_nine_add_two {r k x : ℕ} (hr : 1 ≤ r) (hxU : x < U r)
    (hx : IsEntry r k x) : IsEntry (r + 2) k (9 * x + 2) := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [variation_nine_add_two hx.1, hx.2.1]
  · rw [filter_range_card_eq_length]
    let S1 := (Finset.range x).filter (fun y => decide (0 < y ∧ variation y = r) = true)
    let S2 := (Finset.range (9 * x + 2)).filter
      (fun y => decide (0 < y ∧ variation y = r + 2) = true)
    have himg : S2 = S1.image (fun z => 9 * z + 2) := by
      ext y
      simp only [S2, S1, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.mem_image]
      constructor
      · rintro ⟨hy_lt, hy0, hyv⟩
        have hyU : y < 9 * U r := by omega
        obtain ⟨z, _, hz0, hzv, rfl⟩ := (prefix_bijection hr hyU).mp ⟨hy0, hyv⟩
        exact ⟨z, ⟨by omega, hz0, hzv⟩, rfl⟩
      · rintro ⟨z, ⟨hzx, hz0, hzv⟩, rfl⟩
        refine ⟨by omega, by omega, ?_⟩
        rw [variation_nine_add_two hz0, hzv]
    have hcard_eq : S2.card = S1.card := by
      rw [himg]
      exact Finset.card_image_of_injective S1 fun z₁ z₂ h => by omega
    have hx_len := hx.2.2
    rw [filter_range_card_eq_length] at hx_len
    exact hcard_eq.trans hx_len

end OMA.P_oeis_a297442

theorem OMA.solution : type_of% @OMA.S_oeis_a297442.main := by
  intro k
  choose c hc using fun r => OMA.P_oeis_a297442.exists_isEntry r k
  refine ⟨c, hc, 2 * k + 1, fun n hn => ?_⟩
  have hstep : ∀ m : ℕ, 2 * k + 1 ≤ m → c (m + 2) = 9 * c m + 2 := by
    intro m hm
    have hm1 : 1 ≤ m := by omega
    have hk_lt : k < OMA.P_oeis_a297442.countPrefix m := OMA.P_oeis_a297442.countPrefix_gt hm
    have hmU : c m < OMA.P_oeis_a297442.U m := OMA.P_oeis_a297442.lt_U_of_isEntry hk_lt (hc m)
    have he := OMA.P_oeis_a297442.isEntry_nine_add_two hm1 hmU (hc m)
    exact OMA.P_oeis_a297442.isEntry_unique (hc (m + 2)) he
  have h1 := hstep n hn
  have h2 := hstep (n + 1) (by omega)
  rw [show (n + 1) + 2 = n + 3 by omega] at h2
  omega
