import OMAStatements.S_mo_308567

open OMA.S_mo_308567

lemma oma308567_term_le {I : Type} [Fintype I] (M : Matrix I I ℕ)
    (hM : M * M = M) (i j k : I) : M i k * M k j ≤ M i j := by
  classical
  calc
    M i k * M k j ≤ ∑ t : I, M i t * M t j :=
      Finset.single_le_sum (fun t _ => Nat.zero_le (M i t * M t j))
        (Finset.mem_univ k)
    _ = M i j := congrFun (congrFun hM i) j

lemma oma308567_zero {I : Type} [Fintype I] (M : Matrix I I ℕ)
    (hM : M * M = M) (hd : ∀ i, M i i = 0) : M = 0 := by
  classical
  let S (i : I) : Finset I := Finset.univ.filter (fun j => M i j ≠ 0)
  have hS (i j : I) : j ∈ S i ↔ M i j ≠ 0 := by simp [S]
  have hrow (n : ℕ) : ∀ i, (S i).card = n → ∀ j, M i j = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi j
      by_contra hij
      have hex : ∃ k : I, M i k * M k j ≠ 0 := by
        by_contra hn
        push Not at hn
        have hsum : (∑ k : I, M i k * M k j) = 0 :=
          Finset.sum_eq_zero (fun k _ => hn k)
        apply hij
        exact (congrFun (congrFun hM i) j).symm.trans hsum
      obtain ⟨k, hk⟩ := hex
      have hik : M i k ≠ 0 := fun h => hk (by rw [h, zero_mul])
      have hkj : M k j ≠ 0 := fun h => hk (by rw [h, mul_zero])
      have hsub : S k ⊆ S i := by
        intro t ht
        apply (hS i t).2
        have hkt := (hS k t).1 ht
        have hle := oma308567_term_le M hM i t k
        exact Nat.ne_of_gt (lt_of_lt_of_le
          (Nat.mul_pos (Nat.pos_of_ne_zero hik) (Nat.pos_of_ne_zero hkt)) hle)
      have hlt : (S k).card < n := by
        rw [← hi]
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun he => (hS k k).1 (he.symm ▸ (hS i k).2 hik) (hd k)⟩
      exact hkj (ih _ hlt k rfl j)
  ext i j
  exact hrow _ i rfl j

theorem OMA.solution : type_of% @OMA.S_mo_308567.main := by
  classical
  intro I _ E hE
  let J : Type := {i : I // E i i = 1}
  letI : DecidableEq J := Classical.decEq J
  letI : Fintype J := inferInstance
  let A : Matrix I J ℕ := fun i j => E i j.val
  let B : Matrix J I ℕ := fun i j => E i.val j
  have hd (i : I) : E i i = 0 ∨ E i i = 1 := by
    have hle := oma308567_term_le E hE i i i
    by_contra hn
    have htwo : 2 ≤ E i i := by omega
    have hh := Nat.mul_le_mul_right (E i i) htwo
    omega
  have hBA : B * A = 1 := by
    ext p q
    change (E * E) p.val q.val = (1 : Matrix J J ℕ) p q
    rw [hE, Matrix.one_apply]
    split_ifs with hpq
    · subst q
      exact p.property
    · have hne : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
      have hmem : p.val ∈ (Finset.univ : Finset I).erase q.val :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      have hle := Finset.single_le_sum
        (f := fun t : I => E p.val t * E t q.val)
        (fun t _ => Nat.zero_le (E p.val t * E t q.val)) hmem
      have hsum := Finset.sum_erase_add
        (s := (Finset.univ : Finset I)) (fun t : I => E p.val t * E t q.val)
        (Finset.mem_univ q.val)
      change _ + _ = (E * E) p.val q.val at hsum
      rw [hE, q.property, mul_one] at hsum
      rw [p.property, one_mul] at hle
      omega
  let P : Matrix I I ℕ := A * B
  have hPEle (i j : I) : P i j ≤ E i j := by
    change (∑ k : J, E i k.val * E k.val j) ≤ E i j
    calc
      _ = ∑ k ∈ Finset.univ.filter (fun t : I => E t t = 1), E i k * E k j := by
        symm
        exact Finset.sum_subtype _ (by simp) _
      _ ≤ ∑ k : I, E i k * E k j := Finset.sum_le_sum_of_subset
        (Finset.filter_subset _ _)
      _ = E i j := congrFun (congrFun hE i) j
  let R : Matrix I I ℕ := fun i j => E i j - P i j
  have hsplit : E = P + R := by
    ext i j
    exact (Nat.add_sub_of_le (hPEle i j)).symm
  have hEA : E * A = A := by
    ext i j
    change (E * E) i j.val = E i j.val
    rw [hE]
  have hBE : B * E = B := by
    ext i j
    change (E * E) i.val j = E i.val j
    rw [hE]
  have hPP : P * P = P := by
    change (A * B) * (A * B) = A * B
    calc
      _ = A * ((B * A) * B) := by simp only [Matrix.mul_assoc]
      _ = A * B := by rw [hBA, Matrix.one_mul]
  have hPR : P * R = 0 := by
    have hp : P * E = P := by
      change (A * B) * E = A * B
      rw [Matrix.mul_assoc, hBE]
    rw [hsplit, mul_add, hPP] at hp
    exact add_left_cancel (hp.trans (add_zero P).symm)
  have hRP : R * P = 0 := by
    have hp : E * P = P := by
      change E * (A * B) = A * B
      rw [← Matrix.mul_assoc, hEA]
    rw [hsplit, add_mul, hPP] at hp
    exact add_left_cancel (hp.trans (add_zero P).symm)
  have hRR : R * R = R := by
    rw [hsplit, add_mul, mul_add, mul_add, hPP, hPR, hRP, add_zero, zero_add] at hE
    exact add_left_cancel hE
  have hRd (i : I) : R i i = 0 := by
    change E i i - P i i = 0
    apply Nat.sub_eq_zero_of_le
    rcases hd i with hi | hi
    · rw [hi]
      exact Nat.zero_le _
    · let k : J := ⟨i, hi⟩
      have hle := Finset.single_le_sum
        (f := fun t : J => E i t.val * E t.val i)
        (fun t _ => Nat.zero_le (E i t.val * E t.val i)) (Finset.mem_univ k)
      change E i i * E i i ≤ P i i at hle
      simpa only [hi, one_mul] using hle
  have hR : R = 0 := oma308567_zero R hRR hRd
  refine ⟨J, inferInstance, inferInstance, A, B, ?_, hBA⟩
  change P = E
  rw [hsplit, hR, add_zero]
