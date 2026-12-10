import OMAStatements.S_oeis_a245871


open Finset PowerSeries
open scoped BigOperators

namespace A245871Proof

open OMA.S_oeis_a245871 (a good)

private abbrev q1 (n : ℕ) := Fin (n + 1)

private def q0 {n : ℕ} (b : q1 n) : q1 n :=
  ⟨n - b.val, by omega⟩

private theorem q3 {n : ℕ} (u b : q1 n) :
    u.val + b.val = n ↔ u = q0 b := by
  have hb := b.isLt
  constructor
  · intro h
    apply Fin.ext
    change u.val = n - b.val
    omega
  · rintro rfl
    change n - b.val + b.val = n
    omega

private theorem q5 (n : ℕ) :
    Function.Injective (q0 (n := n)) := by
  intro b c h
  have hv : n - b.val = n - c.val := congrArg Fin.val h
  have hb := b.isLt
  have hc := c.isLt
  apply Fin.ext
  omega

private def q4 {n : ℕ} (b c : q1 n) : Finset (q1 n) :=
  {q0 b, q0 c}

private def q2 {n : ℕ} (b c : q1 n) (p : q1 n × q1 n) : Prop :=
  c = q0 b ∨ (p.1 ∈ q4 b c ∧ p.2 ∈ q4 b c)

private instance {n : ℕ} (b c : q1 n) : DecidablePred (q2 b c) :=
  fun p => by unfold q2; infer_instance

private theorem q9 {n : ℕ} (x : Fin 4 → q1 n) (i : Fin 4) :
    OMA.S_oeis_a245871.get x i.val = (x i).val := by
  simp [OMA.S_oeis_a245871.get, i.isLt]

private theorem qi {n : ℕ} (x : Fin 4 → q1 n) :
    good x = true ↔ q2 (x 1) (x 2) (x 0, x 3) := by
  let g := OMA.S_oeis_a245871.get x
  simp only [good, decide_eq_true_eq]
  change (∀ i < 2, ∃ s < 3, ∃ t < 3, s < t ∧ g (i + s) + g (i + t) = n) ↔ _
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and, Nat.exists_lt_succ_right, Nat.lt_irrefl, false_and, exists_false, false_or, or_false, zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.zero_lt_one, Nat.one_lt_ofNat]
  have h0 : g 0 = (x 0).val := q9 x 0
  have h1 : g 1 = (x 1).val := q9 x 1
  have h2 : g 2 = (x 2).val := q9 x 2
  have h3 : g 3 = (x 3).val := q9 x 3
  rw [h0, h1, h2, h3]
  rw [add_comm (x 1).val (x 2).val, add_comm (x 1).val (x 3).val,
    add_comm (x 2).val (x 3).val]
  simp only [q3, q2, q4, Finset.mem_insert, Finset.mem_singleton]
  tauto

private def qc (n : ℕ) :
    (Fin 4 → q1 n) ≃ (q1 n × q1 n) × (q1 n × q1 n) where
  toFun x := ((x 1, x 2), (x 0, x 3))
  invFun p := ![p.2.1, p.1.1, p.1.2, p.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨b, c⟩, u, v⟩
    rfl

private theorem q6 {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℤ) else 0) = ((Finset.univ.filter p).card : ℤ) := by
  rw [← Finset.sum_filter p (fun _ => (1 : ℤ))]
  simp

private def fiber {n : ℕ} (b c : q1 n) : ℤ :=
  ((Finset.univ.filter (q2 b c)).card : ℤ)

private theorem qg (n : ℕ) :
    a n = ∑ b : q1 n, ∑ c : q1 n, fiber b c := by
  unfold a
  rw [← q6 (fun x : Fin 4 → q1 n => good x = true)]
  calc
    _ = ∑ p : (q1 n × q1 n) × (q1 n × q1 n),
          if q2 p.1.1 p.1.2 p.2 then (1 : ℤ) else 0 := by
        refine Fintype.sum_equiv (qc n) _ _ ?_
        intro x
        exact if_congr (qi x) rfl rfl
    _ = ∑ bc : q1 n × q1 n, fiber bc.1 bc.2 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro bc _
        exact q6 _
    _ = _ := Fintype.sum_prod_type _

private theorem qb {n : ℕ} (b c : q1 n) :
    (q4 b c).card = if c = b then 1 else 2 := by
  by_cases h : c = b
  · subst c
    simp [q4]
  · have hn : q0 b ∉ ({q0 c} : Finset (q1 n)) := by
      intro hm
      have he := Finset.mem_singleton.mp hm
      exact h ((q5 n he).symm)
    rw [if_neg h, q4, Finset.card_insert_of_notMem hn, Finset.card_singleton]

private theorem qd {n : ℕ} (b c : q1 n) :
    fiber b c = if c = q0 b then ((n : ℤ) + 1)^2 else if c = b then 1 else 4 := by
  by_cases h : c = q0 b
  · have hf : Finset.univ.filter (q2 b c) = Finset.univ := by
      ext p
      simp [q2, h]
    rw [fiber, hf, if_pos h]
    simp [Fintype.card_prod, pow_two]
  · have hf : Finset.univ.filter (q2 b c) = q4 b c ×ˢ q4 b c := by
      ext p
      simp [q2, h, Finset.mem_product]
    rw [fiber, hf, Finset.card_product, qb, if_neg h]
    by_cases he : c = b <;> simp [he]

private theorem qa {n : ℕ} (b c : q1 n) :
    fiber b c = 4 + (if c = q0 b then ((n : ℤ) + 1)^2 - 4 else 0)
      - (if c = b then 3 else 0)
      + (if c = b then (if q0 b = b then 3 else 0) else 0) := by
  rw [qd]
  by_cases he : c = b
  · subst c
    by_cases hf : q0 b = b
    · simp [hf]
    · have hc : b ≠ q0 b := fun h => hf h.symm
      simp [hf, hc]
  · by_cases hc : c = q0 b
    · have hf : q0 b ≠ b := fun h => he (hc.trans h)
      simp [hc, hf]
    · simp [he, hc]

private theorem qf {n : ℕ} (b : q1 n) :
    (∑ c : q1 n, fiber b c) =
      ((n : ℤ) + 1) * 4 + (((n : ℤ) + 1)^2 - 4) - 3
        + (if q0 b = b then 3 else 0) := by
  have hsplit :
      (∑ c : q1 n, (4 + if c = q0 b then ((n : ℤ) + 1)^2 - 4 else 0)) =
        (∑ _ : q1 n, (4 : ℤ)) +
          (∑ c : q1 n, if c = q0 b then ((n : ℤ) + 1)^2 - 4 else 0) :=
    Finset.sum_add_distrib
  simp_rw [qa, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [hsplit]

private theorem qe (n : ℕ) :
    (∑ b : q1 n, if q0 b = b then (3 : ℤ) else 0) =
      if Even n then 3 else 0 := by
  by_cases h : Even n
  · have hm := Nat.even_iff.mp h
    let m : q1 n := ⟨n / 2, by omega⟩
    have hpoint (b : q1 n) : q0 b = b ↔ b = m := by
      rw [show (q0 b = b) ↔ (b = q0 b) from eq_comm,
        ← q3 b b]
      constructor
      · intro hb
        apply Fin.ext
        change b.val = n / 2
        omega
      · rintro rfl
        change n / 2 + n / 2 = n
        omega
    simp [h, hpoint]
  · have hnone (b : q1 n) : q0 b ≠ b := by
      intro hb
      have hs := (q3 b b).2 hb.symm
      exact h ⟨b.val, hs.symm⟩
    simp [h, hnone]

private theorem qh (n : ℕ) :
    a n = (n : ℤ)^3 + 7 * (n : ℤ)^2 + 4 * (n : ℤ) - 2 +
      (if Even n then 3 else 0) := by
  rw [qg]
  simp_rw [qf]
  rw [Finset.sum_add_distrib, qe]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

private theorem q7 (n : ℕ) :
    (a n : ℚ) = (n : ℚ)^3 + 7 * (n : ℚ)^2 + 4 * (n : ℚ) - 2 +
      (if Even n then 3 else 0) := by
  rw [qh]
  by_cases h : Even n <;> simp only [h, if_true, if_false] <;> push_cast <;> norm_num

private def term (n : ℕ) : ℚ :=
  if n < 1 then 0 else
    (n : ℚ)^3 + 7 * (n : ℚ)^2 + 4 * (n : ℚ) - 2 + (if Even n then 3 else 0)

private theorem q8 :
    PowerSeries.mk term * ((1 - X)^4 * (1 + X) : PowerSeries ℚ) =
      X * (10 + 15 * X - 15 * X^2 + 3 * X^3 - X^4) := by
  let P : PowerSeries ℚ := PowerSeries.mk term
  change P * _ = _
  have hl : P * ((1 - X)^4 * (1 + X)) =
      P - C 3 * (P * X^1) + C 2 * (P * X^2) + C 2 * (P * X^3)
        - C 3 * (P * X^4) + P * X^5 := by
    simp only [map_ofNat]
    ring
  have hr : (X * (10 + 15 * X - 15 * X^2 + 3 * X^3 - X^4) : PowerSeries ℚ) =
      C 10 * X^1 + C 15 * X^2 - C 15 * X^3 + C 3 * X^4 - X^5 := by
    simp only [map_ofNat]
    ring
  rw [hl, hr]
  apply PowerSeries.ext
  intro k
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow',
    coeff_X_pow, P, coeff_mk]
  by_cases hk : k < 6
  · interval_cases k <;> norm_num [term, Nat.even_iff]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 6 := ⟨k - 6, by omega⟩
    have s1 : m + 6 - 1 = m + 5 := by omega
    have s2 : m + 6 - 2 = m + 4 := by omega
    have s3 : m + 6 - 3 = m + 3 := by omega
    have s4 : m + 6 - 4 = m + 2 := by omega
    have s5 : m + 6 - 5 = m + 1 := by omega
    simp (disch := omega) only [s1, s2, s3, s4, s5, term, if_pos, if_neg,
      Nat.even_iff, Nat.cast_add, Nat.cast_ofNat]
    by_cases hm : m % 2 = 0
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      have h2 : (m + 2) % 2 = 0 := by omega
      have h3 : (m + 3) % 2 ≠ 0 := by omega
      have h4 : (m + 4) % 2 = 0 := by omega
      have h5 : (m + 5) % 2 ≠ 0 := by omega
      have h6 : (m + 6) % 2 = 0 := by omega
      simp [h1, h2, h3, h4, h5, h6]; ring
    · have h1 : (m + 1) % 2 = 0 := by omega
      have h3 : (m + 3) % 2 = 0 := by omega
      have h4 : (m + 4) % 2 ≠ 0 := by omega
      have h5 : (m + 5) % 2 = 0 := by omega
      have h6 : (m + 6) % 2 ≠ 0 := by omega
      simp [hm, h1, h3, h4, h5, h6]; ring

end A245871Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a245871.main := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (fun n => if n < 1 then 0 else (OMA.S_oeis_a245871.a n : ℚ)) =
        A245871Proof.term := by
      funext n
      simp only [A245871Proof.term, A245871Proof.q7]
    rw [h]
    exact A245871Proof.q8
  · intro n _ hn
    rw [A245871Proof.q7, if_pos hn]
    ring
  · intro n _ hn
    rw [A245871Proof.q7, if_neg (Nat.not_even_iff_odd.mpr hn)]
    ring
