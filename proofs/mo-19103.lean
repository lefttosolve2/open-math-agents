import OMAStatements.S_mo_19103
import Mathlib

/-!
(1)-(2) Matrix identities with the cyclicity of the trace. (3) Sign bookkeeping: erasing or
inserting an index i below j flips the sign attached to j, and leaves it unchanged otherwise.
The squares of the wedge and of the contraction cancel in pairs (i < j against j < i); in the
anticommutator the off-diagonal terms cancel pointwise and the diagonal terms give
(∑ φ i * v i) * ω S. (4) Expansion of ∏ (-u i + 1).
-/

open OMA.S_mo_19103 in
theorem OMA.solution : type_of% @OMA.S_mo_19103.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ r F₂ a a_inv h1 h2
    have hpow : ∀ (G : Matrix (Fin r) (Fin r) R) (n : ℕ), (a_inv * G * a) ^ n = a_inv * G ^ n * a := by
      intro G n
      induction n with
      | zero => rw [pow_zero, pow_zero, mul_one, h2]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        calc a_inv * G ^ n * a * (a_inv * G * a) = a_inv * G ^ n * (a * a_inv) * G * a := by
              simp only [mul_assoc]
          _ = a_inv * (G ^ n * G) * a := by
              rw [h1, mul_one]
              simp only [mul_assoc]
    intro n
    refine ⟨hpow F₂ n, ?_⟩
    rw [show -(a_inv * F₂ * a) = a_inv * (-F₂) * a by rw [mul_neg, neg_mul], hpow,
      Matrix.trace_mul_comm, ← mul_assoc, h1, one_mul, sub_self]
  · intro R _ r
    refine ⟨?_, ?_, ?_⟩
    · intro P₁ S₁ P₂ S₂
      simp only [superTrace, blockMul, mul_zero, add_zero, zero_add]
      rw [Matrix.trace_mul_comm P₁, Matrix.trace_mul_comm S₁, sub_self]
    · intro Q₁ R₁ Q₂ R₂
      simp only [superTrace, blockMul, mul_zero, add_zero, zero_add]
      rw [Matrix.trace_mul_comm Q₂, Matrix.trace_mul_comm R₂]
      ring
    · intro a b
      refine ⟨?_, ?_⟩
      · simp only [blockMul, mul_zero, zero_mul, add_zero, zero_add]
      · intro n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have key : ∀ k : ℕ, (b * a) ^ (k + 1) = b * ((a * b) ^ k * a) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, ih, pow_succ]
            simp only [mul_assoc]
        simp only [superTrace]
        rw [key, Matrix.trace_mul_comm, mul_assoc, ← pow_succ, sub_self]
  · intro R _ m v φ ω
    have hsq : ∀ n : ℕ, (-1 : R) ^ n * (-1) ^ n = 1 := fun n => by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have L_erase_lt : ∀ (S : Finset (Fin m)) (i j : Fin m), i ∈ S → i < j →
        (-1 : R) ^ ((S.erase i).filter (· < j)).card = -(-1 : R) ^ (S.filter (· < j)).card := by
      intro S i j hi hij
      rw [Finset.filter_erase]
      have hm : i ∈ S.filter (· < j) := Finset.mem_filter.2 ⟨hi, hij⟩
      rw [← Finset.card_erase_add_one hm, pow_succ]
      ring
    have L_erase_ge : ∀ (S : Finset (Fin m)) (i j : Fin m), ¬ i < j →
        (S.erase i).filter (· < j) = S.filter (· < j) := by
      intro S i j hij
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem (fun h => hij (Finset.mem_filter.1 h).2)
    have L_ins_lt : ∀ (S : Finset (Fin m)) (i j : Fin m), i ∉ S → i < j →
        (-1 : R) ^ ((insert i S).filter (· < j)).card = -(-1 : R) ^ (S.filter (· < j)).card := by
      intro S i j hi hij
      rw [Finset.filter_insert, if_pos hij,
        Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.1 h).1), pow_succ]
      ring
    have L_ins_ge : ∀ (S : Finset (Fin m)) (i j : Fin m), ¬ i < j →
        (insert i S).filter (· < j) = S.filter (· < j) := by
      intro S i j hij
      rw [Finset.filter_insert, if_neg hij]
    have G : ∀ (S : Finset (Fin m)) (F : Fin m → Fin m → R),
        (∀ i j, i ∈ S → j ∈ S → i < j → F i j = -F j i) →
        ∑ i ∈ S, ∑ j ∈ S.erase i, F i j = 0 := by
      intro S F hF
      have hsplit : ∀ i ∈ S, ∑ j ∈ S.erase i, F i j =
          ∑ j ∈ S.filter (· < i), F i j + ∑ j ∈ S.filter (i < ·), F i j := by
        intro i _
        rw [← Finset.sum_filter_add_sum_filter_not (S.erase i) (· < i)]
        congr 1
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨ne_of_lt h.2, h.1⟩, h.2⟩⟩
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun h => ⟨h.1.2, lt_of_le_of_ne (not_lt.1 h.2) (fun e => h.1.1 e.symm)⟩,
            fun h => ⟨⟨h.2.ne', h.1⟩, not_lt.2 h.2.le⟩⟩
      have h2 : ∑ i ∈ S, ∑ j ∈ S.filter (i < ·), F i j =
          -∑ i ∈ S, ∑ j ∈ S.filter (· < i), F i j := by
        rw [Finset.sum_comm' (t' := S) (s' := fun j => S.filter (· < j))]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_filter] at hi
          exact hF i j hi.1 hj hi.2
        · intro x y
          simp only [Finset.mem_filter]
          tauto
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, h2, add_neg_cancel]
    have hee : ∀ S : Finset (Fin m), extWedge v (extWedge v ω) S = 0 := by
      intro S
      simp only [extWedge, Finset.mul_sum]
      refine G S _ ?_
      intro i j hi _ hij
      rw [L_erase_lt S i j hi hij, L_erase_ge S j i (not_lt.2 hij.le), Finset.erase_right_comm]
      ring
    have hii : ∀ S : Finset (Fin m), extContract φ (extContract φ ω) S = 0 := by
      intro S
      simp only [extContract, Finset.mul_sum, Finset.sdiff_insert]
      refine G (Finset.univ \ S) _ ?_
      intro i j hi _ hij
      rw [L_ins_lt S i j (Finset.mem_sdiff.1 hi).2 hij, L_ins_ge S j i (not_lt.2 hij.le),
        Finset.insert_comm]
      ring
    have hsd : ∀ (S : Finset (Fin m)) (i : Fin m),
        Finset.univ \ S.erase i = insert i (Finset.univ \ S) := by
      intro S i
      ext j
      by_cases h : j = i
      · subst h
        simp
      · simp [h]
    have key : ∀ S : Finset (Fin m),
        extWedge v (extContract φ ω) S + extContract φ (extWedge v ω) S =
          (∑ i : Fin m, φ i * v i) * ω S := by
      intro S
      have hX1 : extWedge v (extContract φ ω) S = ∑ i ∈ S, v i * φ i * ω S +
          ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (-1 : R) ^ (S.filter (· < i)).card * v i *
            ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i))) := by
        rw [extWedge, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [extContract, hsd S i, Finset.sum_insert (fun h => (Finset.mem_sdiff.1 h).2 hi),
          L_erase_ge S i i (lt_irrefl i), Finset.insert_erase hi, mul_add, Finset.mul_sum]
        congr 1
        linear_combination (v i * φ i * ω S) * hsq (S.filter (· < i)).card
      have hX2 : extContract φ (extWedge v ω) S = ∑ j ∈ Finset.univ \ S, φ j * v j * ω S +
          ∑ j ∈ Finset.univ \ S, ∑ i ∈ S, (-1 : R) ^ (S.filter (· < j)).card * φ j *
            ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i)) := by
        rw [extContract, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjS : j ∉ S := (Finset.mem_sdiff.1 hj).2
        rw [extWedge, Finset.sum_insert hjS, L_ins_ge S j j (lt_irrefl j),
          Finset.erase_insert hjS, mul_add, Finset.mul_sum]
        congr 1
        linear_combination (φ j * v j * ω S) * hsq (S.filter (· < j)).card
      have hO : (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (-1 : R) ^ (S.filter (· < i)).card * v i *
            ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i)))) +
          (∑ j ∈ Finset.univ \ S, ∑ i ∈ S, (-1 : R) ^ (S.filter (· < j)).card * φ j *
            ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i))) =
            0 := by
        rw [Finset.sum_comm (s := Finset.univ \ S), ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjS : j ∉ S := (Finset.mem_sdiff.1 hj).2
        have hij : j ≠ i := fun e => hjS (e ▸ hi)
        rw [Finset.erase_insert_of_ne hij]
        rcases lt_or_gt_of_ne hij.symm with h | h
        · rw [L_erase_lt S i j hi h, L_ins_ge S j i (not_lt.2 h.le)]
          ring
        · rw [L_erase_ge S i j (not_lt.2 h.le), L_ins_lt S j i hjS h]
          ring
      have hD1 : ∑ i ∈ S, v i * φ i * ω S = ∑ i ∈ S, φ i * v i * ω S :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hX1, hX2, Finset.sum_mul, ← Finset.sum_sdiff (Finset.subset_univ S)]
      linear_combination hO + hD1
    have hlinW : ∀ (f g : Finset (Fin m) → R) (S : Finset (Fin m)),
        extWedge v (fun T => f T + g T) S = extWedge v f S + extWedge v g S := by
      intro f g S
      simp only [extWedge, mul_add, Finset.sum_add_distrib]
    have hlinC : ∀ (f g : Finset (Fin m) → R) (S : Finset (Fin m)),
        extContract φ (fun T => f T + g T) S = extContract φ f S + extContract φ g S := by
      intro f g S
      simp only [extContract, mul_add, Finset.sum_add_distrib]
    refine ⟨hee, hii, fun S => ?_, ?_, ?_⟩
    · rw [koszulOp, show koszulOp v φ ω = fun T => extWedge v ω T + extContract φ ω T from rfl,
        hlinW, hlinC, hee, hii, zero_add, add_zero]
      exact key S
    · intro hω T hT
      have hA : ∀ i ∈ T, (-1 : R) ^ (T.filter (· < i)).card * v i * ω (T.erase i) = 0 :=
        fun i hi => by
          rw [hω _ (by have := Finset.card_erase_add_one hi; omega), mul_zero]
      have hB : ∀ i ∈ Finset.univ \ T,
          (-1 : R) ^ (T.filter (· < i)).card * φ i * ω (insert i T) = 0 := fun i hi => by
        rw [hω _ (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hi).2]; omega), mul_zero]
      rw [koszulOp, extWedge, extContract, Finset.sum_eq_zero hA, Finset.sum_eq_zero hB, add_zero]
    · intro hω T hT
      have hA : ∀ i ∈ T, (-1 : R) ^ (T.filter (· < i)).card * v i * ω (T.erase i) = 0 :=
        fun i hi => by
          rw [hω _ (by have := Finset.card_erase_add_one hi; omega), mul_zero]
      have hB : ∀ i ∈ Finset.univ \ T,
          (-1 : R) ^ (T.filter (· < i)).card * φ i * ω (insert i T) = 0 := fun i hi => by
        rw [hω _ (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hi).2]; omega), mul_zero]
      rw [koszulOp, extWedge, extContract, Finset.sum_eq_zero hA, Finset.sum_eq_zero hB, add_zero]
  · intro R _ m u
    have h4 : koszulCh u = ∏ i : Fin m, (1 - u i) := by
      have h := Finset.prod_add (fun i => -u i) (fun _ => (1 : R)) Finset.univ
      simp only [Finset.prod_const_one, mul_one] at h
      rw [show (∏ i : Fin m, (1 - u i)) = ∏ i : Fin m, (-u i + 1) from
        Finset.prod_congr rfl fun i _ => by ring, h, Finset.powerset_univ, koszulCh]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [show (∏ i ∈ S, -u i) = ∏ i ∈ S, ((-1) * u i) from
        Finset.prod_congr rfl fun i _ => (neg_one_mul _).symm, Finset.prod_mul_distrib,
        Finset.prod_const]
    refine ⟨h4, fun x t h => ?_⟩
    rw [h4, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => h i
