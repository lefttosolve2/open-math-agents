import OMAStatements.S_mo_275874

open Finset

section Counting

variable {X Y : Type} [Fintype X] [DecidableEq Y]

private def collisions (f : X → Y) : ℕ :=
  ∑ x : X, ∑ y : X, if f x = f y then 1 else 0

private theorem image_card_mul_collisions (f : X → Y) :
    Fintype.card X ^ 2 ≤ (univ.image f).card * collisions f := by
  classical
  let S := (univ : Finset X).image f
  let m (y : Y) := ((univ : Finset X).filter fun x => f x = y).card
  have hm : Fintype.card X = ∑ y ∈ S, m y := by
    simpa [S, m] using card_eq_sum_card_image f (univ : Finset X)
  have hc : collisions f = ∑ y ∈ S, m y ^ 2 := by
    calc
      collisions f = ∑ x : X, m (f x) := by
        simp only [collisions, m, card_filter, eq_comm]
      _ = ∑ y ∈ S, ∑ x ∈ univ.filter (fun x => f x = y), m (f x) := by
        symm
        exact sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem f (mem_univ x)) _
      _ = ∑ y ∈ S, m y ^ 2 := by
        apply sum_congr rfl
        intro y _
        calc
          (∑ x ∈ univ.filter (fun x => f x = y), m (f x)) =
              ∑ _x ∈ univ.filter (fun x => f x = y), m y := by
            apply sum_congr rfl
            intro x hx
            rw [(mem_filter.mp hx).2]
          _ = m y ^ 2 := by simp [m, pow_two]
  simpa [← hm, ← hc, S] using
    (sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) m)

end Counting

section FiniteField

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private def weightedSum {k : ℕ} {B : Finset K} (c : Fin k → K) (x : Fin k → ↥B) : K :=
  ∑ i, c i * (x i : K)

-- Distinct input tuples can collide for at most one choice of a coefficient
-- after all other coefficients have been fixed.
private theorem collision_count {k : ℕ} {B : Finset K} {x y : Fin k → ↥B} (hne : x ≠ y) :
    Fintype.card K * (∑ c : Fin k → K, if weightedSum c x = weightedSum c y then 1 else 0) ≤
      Fintype.card (Fin k → K) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  have hdiff : (x i : K) - (y i : K) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hi (Subtype.ext h))
  let C : Finset (Fin k → K) := univ.filter fun c => weightedSum c x = weightedSum c y
  let replace (p : ↥C × K) : Fin k → K := Function.update p.1.val i p.2
  have hinj : Function.Injective replace := by
    intro p q hpq
    have hu : p.2 = q.2 := by simpa [replace] using congrFun hpq i
    have hrest (j : Fin k) (hj : j ≠ i) : p.1.val j = q.1.val j := by
      simpa [replace, Function.update_of_ne hj] using congrFun hpq j
    have hsplit (c : ↥C) :
        (∑ j ∈ univ.erase i, c.val j * ((x j : K) - (y j : K))) +
          c.val i * ((x i : K) - (y i : K)) = 0 := by
      rw [sum_erase_add _ _ (mem_univ i), show
        (∑ j, c.val j * ((x j : K) - (y j : K))) = weightedSum c.val x - weightedSum c.val y
          by simp [weightedSum, mul_sub, sum_sub_distrib]]
      exact sub_eq_zero.mpr (mem_filter.mp c.property).2
    have hparts :
        (∑ j ∈ univ.erase i, p.1.val j * ((x j : K) - (y j : K))) =
          ∑ j ∈ univ.erase i, q.1.val j * ((x j : K) - (y j : K)) := by
      apply sum_congr rfl
      intro j hj
      rw [hrest j (mem_erase.mp hj).1]
    have hmul : p.1.val i * ((x i : K) - (y i : K)) =
        q.1.val i * ((x i : K) - (y i : K)) := by
      have hp := hsplit p.1
      rw [hparts] at hp
      linear_combination hp - hsplit q.1
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) hu
    rcases eq_or_ne j i with rfl | hj
    · exact mul_right_cancel₀ hdiff hmul
    · exact hrest j hj
  have hcards := Fintype.card_le_of_injective replace hinj
  rw [Fintype.card_prod, Fintype.card_coe] at hcards
  rw [Nat.mul_comm, ← card_filter]
  exact hcards

private theorem exists_large_image {k : ℕ} (B : Finset K)
    (hB : Fintype.card K < B.card ^ k) :
    ∃ c : Fin k → K, Fintype.card K < 2 * (univ.image (weightedSum (B := B) c)).card := by
  classical
  let X := Fin k → ↥B
  let Q := Fin k → K
  let N := Fintype.card K
  let M := Fintype.card X
  let L := Fintype.card Q
  let f (c : Q) := weightedSum (B := B) c
  have hM : N < M := by simpa [M, N, X, Fintype.card_pi_const] using hB
  have htotal : ∑ c : Q, N * collisions (f c) ≤ L * (N * M + M ^ 2) := by
    simp only [collisions, mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ : X => N * L + M * L) fun x _ => ?_).trans ?_
    · rw [sum_comm]
      calc
        (∑ y : X, ∑ c : Q, N * (if f c x = f c y then 1 else 0)) =
            ∑ y : X, N * ∑ c : Q, if f c x = f c y then 1 else 0 := by
          simp only [mul_sum]
        _ ≤ ∑ y : X, ((if y = x then N * L else 0) + L) := by
          apply sum_le_sum
          intro y _
          by_cases h : y = x
          · subst y
            simp [L]
          · simp only [h, if_false, zero_add]
            exact collision_count (B := B) (Ne.symm h)
        _ = N * L + M * L := by
          rw [sum_add_distrib, Fintype.sum_ite_eq']; simp [M]
    · simp only [sum_const, card_univ, nsmul_eq_mul]
      change M * (N * L + M * L) ≤ L * (N * M + M ^ 2)
      exact le_of_eq (by ring)
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le (f := fun c : Q => N * collisions (f c))
    (g := fun _ => N * M + M ^ 2) univ_nonempty (by simpa [L] using htotal)
  refine ⟨c, ?_⟩
  by_contra! hsmall
  have hcs := image_card_mul_collisions (f c)
  have hbound : 2 * M ^ 2 ≤ N * collisions (f c) := by
    calc
      2 * M ^ 2 ≤ 2 * ((univ.image (f c)).card * collisions (f c)) :=
        Nat.mul_le_mul_left _ hcs
      _ = (2 * (univ.image (f c)).card) * collisions (f c) := by rw [Nat.mul_assoc]
      _ ≤ N * collisions (f c) := Nat.mul_le_mul_right _ hsmall
  have hstrict : N * M < M ^ 2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right hM (by omega)
  omega

private theorem dense_sums {k : ℕ} (B : Finset K) (hB : Fintype.card K < B.card ^ k) :
    ∃ c : Fin k → K, ∀ v : K, ∃ x y : Fin k → ↥B,
      weightedSum c x + weightedSum c y = v := by
  classical
  obtain ⟨c, hc⟩ := exists_large_image B hB
  refine ⟨c, fun v => ?_⟩
  let S := univ.image (weightedSum (B := B) c)
  let e : K ↪ K := ⟨fun y => v - y, fun x y h => by dsimp at h; linear_combination -h⟩
  have hcard : (univ : Finset K).card < S.card + (S.map e).card := by
    simpa [S, two_mul] using hc
  obtain ⟨s, hs⟩ := inter_nonempty_of_card_lt_card_add_card
    (subset_univ S) (subset_univ (S.map e)) hcard
  obtain ⟨hs₁, hs₂⟩ := mem_inter.mp hs
  obtain ⟨x, _, rfl⟩ := mem_image.mp hs₁
  obtain ⟨t, ht, he⟩ := mem_map.mp hs₂
  obtain ⟨y, _, rfl⟩ := mem_image.mp ht
  change v - weightedSum c y = weightedSum c x at he
  exact ⟨x, y, by linear_combination -he⟩

private theorem two_units (hK : 2 < Fintype.card K) (a : K) :
    ∃ u v : Kˣ, (u : K) + (v : K) = a := by
  classical
  have hpair : ({0, a} : Finset K).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card
    (t := (univ : Finset K)) (by simpa using hpair.trans_lt hK)
  simp only [mem_insert, mem_singleton, not_or] at hu
  exact ⟨Units.mk0 u hu.1, Units.mk0 (a - u) (sub_ne_zero.mpr (Ne.symm hu.2)), by simp⟩

end FiniteField

theorem OMA.solution : type_of% @OMA.S_mo_275874.main := by
  classical
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkε : 1 < ε * (k : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hk
  have hkpos : 0 < k := by
    by_contra! hn
    have : k = 0 := by omega
    norm_num [this] at hkε
  let b := (k + k) + (k + k)
  have hb : 0 < b := by dsimp [b]; omega
  refine ⟨b, hb, ?_⟩
  intro F _ _ n A hA
  let V := Fin n → F
  let N := Fintype.card V
  have hN : 1 ≤ N := Fintype.card_pos
  have hApos : 0 < A.card := by
    exact_mod_cast (Real.rpow_pos_of_pos (show (0 : ℝ) < N by exact_mod_cast hN) ε).trans_le hA
  have small (hsmall : N ≤ 2) : A = univ := by
    apply eq_univ_of_card
    change A.card = N
    have hle : A.card ≤ N := card_le_univ A
    have hgt : 1 < N → 1 < A.card := by
      intro hn
      exact_mod_cast (Real.one_lt_rpow (show (1 : ℝ) < N by exact_mod_cast hn) hε).trans_le hA
    by_cases hn : 1 < N
    · have := hgt hn
      omega
    · omega
  by_cases hsmall : N ≤ 2
  · have hAll := small hsmall
    refine ⟨fun _ => LinearEquiv.refl F V, fun v => ?_⟩
    let i : Fin b := ⟨0, hb⟩
    refine ⟨fun j => if j = i then v else 0, fun j => by simp [hAll], ?_⟩
    change (∑ j : Fin b, if j = i then v else (0 : V)) = v
    simp
  have hn : n ≠ 0 := by
    intro hn
    subst n
    have hcard : N = 1 := by simp [N, V]
    omega
  obtain ⟨p, hp⟩ := CharP.exists F
  let : CharP F p := hp
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : NeZero n := ⟨hn⟩
  let K := FiniteField.Extension F p n
  let : Fintype K := Fintype.ofFinite K
  let e : V ≃ₗ[F] K := LinearEquiv.ofFinrankEq _ _ (by
    rw [FiniteField.finrank_extension]
    simp [V])
  have hK : Fintype.card K = N := (Fintype.card_congr e.toEquiv).symm
  let B : Finset K := A.map e.toEquiv.toEmbedding
  have hB : Fintype.card K < B.card ^ k := by
    rw [hK, card_map]
    exact_mod_cast (show (N : ℝ) < (A.card : ℝ) ^ k from
      calc
        (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ < (N : ℝ) ^ (ε * k) := Real.rpow_lt_rpow_of_exponent_lt
          (by exact_mod_cast (show 1 < N by omega)) hkε
        _ = ((N : ℝ) ^ ε) ^ k := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ ≤ (A.card : ℝ) ^ k := by gcongr)
  obtain ⟨c, hc⟩ := dense_sums B hB
  have hsplit : ∀ i, ∃ u w : Kˣ, (u : K) + (w : K) = c i :=
    fun i => two_units (hK ▸ (show 2 < N by omega)) (c i)
  choose u w huw using hsplit
  let d : Fin (k + k) → Kˣ := Fin.addCases u w
  let T (j : Fin (k + k)) : V ≃ₗ[F] V :=
    e.trans (((d j).mulLeftLinearEquiv F K).trans e.symm)
  refine ⟨Fin.addCases T T, fun v => ?_⟩
  obtain ⟨x, y, hxy⟩ := hc (e v)
  let lift (z : Fin k → ↥B) (i : Fin k) : V := e.symm (z i)
  let twice (z : Fin k → ↥B) : Fin (k + k) → V := Fin.addCases (lift z) (lift z)
  have hmem (z : Fin k → ↥B) (i : Fin k) : lift z i ∈ A := by
    obtain ⟨a, ha, he⟩ := mem_map.mp (z i).property
    change e a = (z i : K) at he
    simpa [lift, ← he] using ha
  refine ⟨Fin.addCases (twice x) (twice y), ?_, ?_⟩
  · change ∀ i : Fin ((k + k) + (k + k)), Fin.addCases (twice x) (twice y) i ∈ A
    simp only [Fin.forall_fin_add, twice, Fin.addCases_left, Fin.addCases_right]
    exact ⟨⟨hmem x, hmem x⟩, ⟨hmem y, hmem y⟩⟩
  · have hblock (z : Fin k → ↥B) : e (∑ j, T j (twice z j)) = weightedSum c z := by
      rw [map_sum, Fin.sum_univ_add]
      simp only [T, LinearEquiv.trans_apply, Units.mulLeftLinearEquiv_apply,
        LinearEquiv.apply_symm_apply, d, twice, Fin.addCases_left, Fin.addCases_right, lift]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← add_mul, huw]
    apply e.injective
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rwa [map_add, hblock, hblock]
