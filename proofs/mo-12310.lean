import OMAStatements.S_mo_12310
import Mathlib

/-!
Proof of mo-12310:

For each `S : Finset L` and `k = m - S.card`, let `O = oddColumns adj S`.
1. Only vertices `j ∈ O` contribute `1 (mod 2)` to `∑ j ∈ T, degreeInto adj S j`, so
   `(∑ j ∈ T, degreeInto adj S j) % 2 = (T ∩ O).card % 2`.
2. Hence `∑ T ∈ univ.powersetCard k, (-1 : ℤ) ^ (T ∩ O).card = choose |R| k - 2 * oddCount adj S k`.
3. Expanding `∏ j ∈ univ, (1 + C (if j ∈ O then -1 else 1) * X)` in `ℤ[X]` shows it equals
   `(1 - X)^o * (1 + X)^(|R| - o)` on one hand and `∑ T ∈ univ.powerset, C ((-1)^(T ∩ O).card) * X^T.card`
   on the other; extracting the coefficient of `X^k` matches (2) and yields the identity.
-/

namespace MO12310Proof

open Finset Polynomial

lemma sum_mod_two_of_odd {α : Type*} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, f x % 2 = 1) :
    (∑ x ∈ s, f x) % 2 = s.card % 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha1 := hf a (Finset.mem_cons_self a s)
    have hs1 := ih fun x hx => hf x (Finset.mem_cons_of_mem hx)
    simp only [Finset.sum_cons, Finset.card_cons]
    omega

lemma sum_mod_two_of_even {α : Type*} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, f x % 2 = 0) :
    (∑ x ∈ s, f x) % 2 = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha0 := hf a (Finset.mem_cons_self a s)
    have hs0 := ih fun x hx => hf x (Finset.mem_cons_of_mem hx)
    simp only [Finset.sum_cons]
    omega

lemma degreeInto_sum_mod_two {L R : Type} [Fintype R] [DecidableEq R]
    (adj : L → R → Bool) (S : Finset L) (T : Finset R) :
    (∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 =
      (T ∩ OMA.S_mo_12310.oddColumns adj S).card % 2 := by
  let O := OMA.S_mo_12310.oddColumns adj S
  have hsum : ∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j =
      (∑ j ∈ T.filter (fun j => j ∈ O), OMA.S_mo_12310.degreeInto adj S j) +
      (∑ j ∈ T.filter (fun j => j ∉ O), OMA.S_mo_12310.degreeInto adj S j) :=
    (Finset.sum_filter_add_sum_filter_not T (fun j => j ∈ O) _).symm
  have h1 : (∑ j ∈ T.filter (fun j => j ∈ O), OMA.S_mo_12310.degreeInto adj S j) % 2 =
      (T.filter (fun j => j ∈ O)).card % 2 := by
    apply sum_mod_two_of_odd
    intro j hj
    have hjO := (Finset.mem_filter.mp hj).2
    simpa [O, OMA.S_mo_12310.oddColumns] using hjO
  have h0 : (∑ j ∈ T.filter (fun j => j ∉ O), OMA.S_mo_12310.degreeInto adj S j) % 2 = 0 := by
    apply sum_mod_two_of_even
    intro j hj
    have hjO := (Finset.mem_filter.mp hj).2
    simp only [O, OMA.S_mo_12310.oddColumns, Finset.mem_filter, Finset.mem_univ, true_and] at hjO
    omega
  have hinter : T.filter (fun j => j ∈ O) = T ∩ OMA.S_mo_12310.oddColumns adj S :=
    Finset.filter_mem_eq_inter
  rw [hsum, hinter]
  rw [hinter] at h1
  omega

lemma neg_one_pow_eq_of_mod_two (n : ℕ) :
    (-1 : ℤ) ^ n = if n % 2 = 1 then -1 else 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hmod : (2 * k) % 2 = 0 := by omega
    rw [if_neg (by omega), pow_mul]
    norm_num
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    rw [if_pos hmod, pow_succ, pow_mul]
    norm_num

lemma poly_prod_expand {R : Type} [DecidableEq R] (U : Finset R) (s : R → ℤ) :
    ∏ j ∈ U, ((1 : ℤ[X]) + C (s j) * X) =
      ∑ T ∈ U.powerset, C (∏ j ∈ T, s j) * X ^ T.card := by
  induction U using Finset.cons_induction with
  | empty => simp
  | cons a U ha ih =>
    rw [Finset.prod_cons, ih, add_mul, one_mul, Finset.mul_sum]
    have hpow : (U.cons a ha).powerset = U.powerset ∪ U.powerset.image (insert a) := by
      ext T
      simp only [Finset.mem_union, Finset.mem_powerset, Finset.mem_image]
      constructor
      · intro hT
        by_cases haT : a ∈ T
        · right
          refine ⟨T.erase a, ?_, Finset.insert_erase haT⟩
          intro x hx
          have hxT := hT (Finset.erase_subset _ _ hx)
          rcases Finset.mem_cons.mp hxT with hxa | hxU
          · rw [hxa] at hx
            exact absurd hx (Finset.notMem_erase a T)
          · exact hxU
        · left
          intro x hx
          rcases Finset.mem_cons.mp (hT hx) with hxa | hxU
          · rw [hxa] at hx
            exact absurd hx haT
          · exact hxU
      · rintro (hT | ⟨T', hT', rfl⟩)
        · exact fun x hx => Finset.mem_cons_of_mem (hT hx)
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hxT'
          · rw [hxa]
            exact Finset.mem_cons_self a U
          · exact Finset.mem_cons_of_mem (hT' hxT')
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_image] at hT2
      rcases hT2 with ⟨T', _, rfl⟩
      have haU : a ∈ insert a T' := Finset.mem_insert_self a T'
      exact ha (Finset.mem_powerset.mp hT1 haU)
    have hinj : Set.InjOn (insert a) (U.powerset : Set (Finset R)) := by
      intro T1 hT1 T2 hT2 heq
      have h1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp hT1 h)
      have h2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp hT2 h)
      calc T1 = (insert a T1).erase a := (Finset.erase_insert h1).symm
        _ = (insert a T2).erase a := by rw [heq]
        _ = T2 := Finset.erase_insert h2
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
    rw [Finset.prod_insert haT, Finset.card_insert_of_notMem haT, map_mul, pow_succ]
    ring

lemma prod_factor_split {R : Type} [Fintype R] [DecidableEq R] (O : Finset R) :
    ((1 - X) ^ O.card * (1 + X) ^ (Fintype.card R - O.card) : ℤ[X]) =
      ∏ j ∈ (univ : Finset R), ((1 : ℤ[X]) + C (if j ∈ O then (-1 : ℤ) else 1) * X) := by
  let s : R → ℤ := fun j => if j ∈ O then -1 else 1
  rw [← Finset.prod_filter_mul_prod_filter_not (univ : Finset R) (fun j => j ∈ O)]
  have h1 : ∏ j ∈ (univ : Finset R).filter (fun j => j ∈ O), ((1 : ℤ[X]) + C (s j) * X) =
      (1 - X) ^ O.card := by
    have hO : (univ : Finset R).filter (fun j => j ∈ O) = O := by
      ext j; simp
    rw [hO]
    have hcon : ∏ j ∈ O, ((1 : ℤ[X]) + C (s j) * X) = ∏ _j ∈ O, ((1 : ℤ[X]) - X) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [s, if_pos hj, map_neg, map_one]
      ring
    rw [hcon, Finset.prod_const]
  have h2 : ∏ j ∈ (univ : Finset R).filter (fun j => j ∉ O), ((1 : ℤ[X]) + C (s j) * X) =
      (1 + X) ^ (Fintype.card R - O.card) := by
    have hcon : ∏ j ∈ (univ : Finset R).filter (fun j => j ∉ O), ((1 : ℤ[X]) + C (s j) * X) =
        ∏ _j ∈ (univ : Finset R).filter (fun j => j ∉ O), ((1 : ℤ[X]) + X) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjO := (Finset.mem_filter.mp hj).2
      simp only [s, if_neg hjO, map_one, one_mul]
    rw [hcon, Finset.prod_const]
    have hc : ((univ : Finset R).filter (fun j => j ∉ O)).card = Fintype.card R - O.card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset R)) (fun j => j ∈ O)
      have hO : (univ : Finset R).filter (fun j => j ∈ O) = O := by ext j; simp
      rw [hO, Finset.card_univ] at hsum
      omega
    rw [hc]
  rw [h1, h2]

lemma prod_s_eq_neg_one_pow {R : Type} [DecidableEq R] (O T : Finset R) :
    (∏ j ∈ T, (if j ∈ O then (-1 : ℤ) else 1)) = (-1 : ℤ) ^ (T ∩ O).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun j => j ∈ O)]
  have h1 : ∏ j ∈ T.filter (fun j => j ∈ O), (if j ∈ O then (-1 : ℤ) else 1) =
      (-1 : ℤ) ^ (T ∩ O).card := by
    rw [Finset.filter_mem_eq_inter]
    have hcon : ∏ j ∈ T ∩ O, (if j ∈ O then (-1 : ℤ) else 1) = ∏ _j ∈ T ∩ O, (-1 : ℤ) := by
      refine Finset.prod_congr rfl fun j hj => if_pos (Finset.mem_inter.mp hj).2
    rw [hcon, Finset.prod_const]
  have h2 : ∏ j ∈ T.filter (fun j => j ∉ O), (if j ∈ O then (-1 : ℤ) else 1) = 1 := by
    have hcon : ∏ j ∈ T.filter (fun j => j ∉ O), (if j ∈ O then (-1 : ℤ) else 1) =
        ∏ _j ∈ T.filter (fun j => j ∉ O), (1 : ℤ) := by
      refine Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_filter.mp hj).2
    rw [hcon, Finset.prod_const, one_pow]
  rw [h1, h2, mul_one]

lemma pointwise_eq {L R : Type} [Fintype R] [DecidableEq R]
    (adj : L → R → Bool) (S : Finset L) (k : ℕ) :
    2 * (OMA.S_mo_12310.oddCount adj S k : ℤ) =
      (Nat.choose (Fintype.card R) k : ℤ) -
        coeff (((1 - X) ^ (OMA.S_mo_12310.oddColumns adj S).card *
          (1 + X) ^ (Fintype.card R - (OMA.S_mo_12310.oddColumns adj S).card)) : ℤ[X]) k := by
  let O := OMA.S_mo_12310.oddColumns adj S
  let P := (univ : Finset R).powersetCard k
  have hcoeff :
      coeff (((1 - X) ^ O.card * (1 + X) ^ (Fintype.card R - O.card)) : ℤ[X]) k =
      ∑ T ∈ P, (-1 : ℤ) ^ (T ∩ O).card := by
    rw [prod_factor_split O, poly_prod_expand univ (fun j => if j ∈ O then -1 else 1)]
    rw [finsetSum_coeff]
    have hterm :
        ∑ T ∈ (univ : Finset R).powerset,
          coeff (C (∏ j ∈ T, if j ∈ O then (-1 : ℤ) else 1) * X ^ T.card) k =
        ∑ T ∈ (univ : Finset R).powerset,
          (if T.card = k then (-1 : ℤ) ^ (T ∩ O).card else 0) := by
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [coeff_C_mul_X_pow, prod_s_eq_neg_one_pow O T]
      by_cases hcard : T.card = k
      · rw [if_pos hcard, if_pos hcard.symm]
      · rw [if_neg hcard, if_neg (Ne.symm hcard)]
    rw [hterm, ← Finset.sum_filter]
    have hfilt : (univ : Finset R).powerset.filter (fun T => T.card = k) = P := by
      ext T
      simp [P, Finset.mem_powersetCard]
    rw [hfilt]
  have halt :
      ∑ T ∈ P, (-1 : ℤ) ^ (T ∩ O).card =
      (Nat.choose (Fintype.card R) k : ℤ) - 2 * (OMA.S_mo_12310.oddCount adj S k : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not P
      (fun T => (∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1)]
    have hodd :
        ∑ T ∈ P.filter (fun T => (∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1),
          (-1 : ℤ) ^ (T ∩ O).card =
        -(OMA.S_mo_12310.oddCount adj S k : ℤ) := by
      have hcon :
          ∑ T ∈ P.filter (fun T => (∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1),
            (-1 : ℤ) ^ (T ∩ O).card =
          ∑ _T ∈ P.filter (fun T => (∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1),
            (-1 : ℤ) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hpar := degreeInto_sum_mod_two adj S T
        dsimp [O] at hpar ⊢
        have hT' := (Finset.mem_filter.mp hT).2
        rw [neg_one_pow_eq_of_mod_two, if_pos (by omega)]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
      change ((P.filter (fun T => (∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1)).card : ℤ) * (-1) =
        -(OMA.S_mo_12310.oddCount adj S k : ℤ)
      simp [OMA.S_mo_12310.oddCount, P]
    have heven :
        ∑ T ∈ P.filter (fun T => ¬(∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1),
          (-1 : ℤ) ^ (T ∩ O).card =
        ((P.filter (fun T => ¬(∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1)).card : ℤ) := by
      have hcon :
          ∑ T ∈ P.filter (fun T => ¬(∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1),
            (-1 : ℤ) ^ (T ∩ O).card =
          ∑ _T ∈ P.filter (fun T => ¬(∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1),
            (1 : ℤ) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hpar := degreeInto_sum_mod_two adj S T
        dsimp [O] at hpar ⊢
        have hT' := (Finset.mem_filter.mp hT).2
        rw [neg_one_pow_eq_of_mod_two, if_neg (by omega)]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_sum :
        (P.filter (fun T => (∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1)).card +
        (P.filter (fun T => ¬(∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1)).card =
        Nat.choose (Fintype.card R) k := by
      rw [Finset.card_filter_add_card_filter_not]
      simp [P, Finset.card_powersetCard, Finset.card_univ]
    have hodd_card :
        (P.filter (fun T => (∑ j ∈ T, OMA.S_mo_12310.degreeInto adj S j) % 2 = 1)).card =
        OMA.S_mo_12310.oddCount adj S k := rfl
    omega
  rw [hcoeff, halt]
  ring

end MO12310Proof

theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact MO12310Proof.pointwise_eq adj S (m - S.card)
