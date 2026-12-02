import OMAReductions.R_oeis_a006960_R2

namespace OMA.R_oeis_a006960_R2_H2_R1

open OMA.S_oeis_a006960

def H1 : Prop :=
  ∀ k : ℕ, 1000 ≤ k → k ≤ 100000 → k % 2 = 0 →
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    10 ^ L ≤ revAdd n →
      ∃ i < L,
        let sum := n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
        sum ≠ 0 ∧ sum ≠ 11

def H2 : Prop :=
  ∀ k : ℕ, 100000 < k → k % 2 = 0 →
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    10 ^ L ≤ revAdd n →
      ∃ i < L,
        let sum := n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
        sum ≠ 0 ∧ sum ≠ 11

def H3 : Prop :=
  ∀ k : ℕ, 1000 ≤ k → k ≤ 100000 → k % 2 = 1 →
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    10 ^ L ≤ revAdd n →
      ∃ i < L,
        let sum := n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
        sum ≠ 0 ∧ sum ≠ 11

def H4 : Prop :=
  ∀ k : ℕ, 100000 < k → k % 2 = 1 →
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    10 ^ L ≤ revAdd n →
      ∃ i < L,
        let sum := n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
        sum ≠ 0 ∧ sum ≠ 11

section

private lemma iter_overflow_ok :
    ∀ (steps cur : ℕ),
      (Nat.rec (motive := fun _ => ℕ → Bool)
        (fun _ => true)
        (fun _ rec x =>
          let L := (Nat.digits 10 x).length
          let nx := revAdd x
          (if 10 ^ L ≤ nx then
            (List.range L).any (fun i =>
              let s := x / 10 ^ i % 10 + x / 10 ^ (L - 1 - i) % 10
              s != 0 && s != 11)
          else true) &&
          rec nx)
        steps cur) = true →
      ∀ j < steps,
        let n := revAdd^[j] cur
        let L := (Nat.digits 10 n).length
        10 ^ L ≤ revAdd n →
          ∃ i < L,
            let sum := n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
            sum ≠ 0 ∧ sum ≠ 11 := by
  intro steps
  induction steps with
  | zero =>
      intro cur _ j hj
      omega
  | succ s ih =>
      intro cur hrec j hj
      change ((let L := (Nat.digits 10 cur).length
          let nx := revAdd cur
          if 10 ^ L ≤ nx then
            (List.range L).any (fun i =>
              let s := cur / 10 ^ i % 10 + cur / 10 ^ (L - 1 - i) % 10
              s != 0 && s != 11)
          else true) &&
        Nat.rec (motive := fun _ => ℕ → Bool)
          (fun _ => true)
          (fun _ rec x =>
            let L := (Nat.digits 10 x).length
            let nx := revAdd x
            (if 10 ^ L ≤ nx then
              (List.range L).any (fun i =>
                let s := x / 10 ^ i % 10 + x / 10 ^ (L - 1 - i) % 10
                s != 0 && s != 11)
            else true) &&
            rec nx)
          s (revAdd cur)) = true at hrec
      rw [Bool.and_eq_true] at hrec
      rcases hrec with ⟨hhead, htail⟩
      cases j with
      | zero =>
          intro n L hle
          change 10 ^ (Nat.digits 10 cur).length ≤ revAdd cur at hle
          dsimp only at hhead
          rw [if_pos hle] at hhead
          obtain ⟨i, hi_mem, hi_ok⟩ := List.any_eq_true.mp hhead
          rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hi_ok
          exact ⟨i, List.mem_range.mp hi_mem, hi_ok⟩
      | succ j' =>
          rw [Function.iterate_succ_apply]
          exact ih (revAdd cur) htail j' (by omega)

private lemma step_500 : revAdd^[500] 196 = 931423633824289735373068912980022207417878996006463505496394221534435934470613658741952102416192959097792354454298681058301624201150137856317064440634435122492605494375600699878703812220089208969284526982429436324128 := by
  decide +kernel

private lemma cert_0_500 :
    (Nat.rec (motive := fun _ => ℕ → Bool)
      (fun _ => true)
      (fun _ rec x =>
        let L := (Nat.digits 10 x).length
        let nx := revAdd x
        (if 10 ^ L ≤ nx then
          (List.range L).any (fun i =>
            let s := x / 10 ^ i % 10 + x / 10 ^ (L - 1 - i) % 10
            s != 0 && s != 11)
        else true) &&
        rec nx)
      500 196) = true := by
  decide +kernel

private lemma cert_500_1000 :
    (Nat.rec (motive := fun _ => ℕ → Bool)
      (fun _ => true)
      (fun _ rec x =>
        let L := (Nat.digits 10 x).length
        let nx := revAdd x
        (if 10 ^ L ≤ nx then
          (List.range L).any (fun i =>
            let s := x / 10 ^ i % 10 + x / 10 ^ (L - 1 - i) % 10
            s != 0 && s != 11)
        else true) &&
        rec nx)
      500 931423633824289735373068912980022207417878996006463505496394221534435934470613658741952102416192959097792354454298681058301624201150137856317064440634435122492605494375600699878703812220089208969284526982429436324128) = true := by
  decide +kernel

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006960_R2.H2 := by
  intro h1 h2 h3 h4 k
  by_cases hk500 : k < 500
  · exact iter_overflow_ok 500 196 cert_0_500 k hk500
  · by_cases hk1000 : k < 1000
    · have hadd : revAdd^[k] 196 = revAdd^[k - 500] 931423633824289735373068912980022207417878996006463505496394221534435934470613658741952102416192959097792354454298681058301624201150137856317064440634435122492605494375600699878703812220089208969284526982429436324128 := by
        rw [← step_500, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      dsimp only
      rw [hadd]
      exact iter_overflow_ok 500 931423633824289735373068912980022207417878996006463505496394221534435934470613658741952102416192959097792354454298681058301624201150137856317064440634435122492605494375600699878703812220089208969284526982429436324128 cert_500_1000 (k - 500) (by omega)
    · rcases Nat.mod_two_eq_zero_or_one k with hp | hp
      · by_cases hk100k : k ≤ 100000
        · exact h1 k (by omega) hk100k hp
        · exact h2 k (by omega) hp
      · by_cases hk100k : k ≤ 100000
        · exact h3 k (by omega) hk100k hp
        · exact h4 k (by omega) hp

end OMA.R_oeis_a006960_R2_H2_R1
