import OMAStatements.S_mo_397393

namespace OMA.X_mo_397393
open Matrix Finset

section gen
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem entries_iff (a b c d : K) (h2 : (2:K) ≠ 0) (hdet : a * d - b * c = 1) :
    (a * (a * a + b * c) + b * (c * a + d * c) = 1 ∧ a * (a * b + b * d) + b * (c * b + d * d) = 0 ∧
      c * (a * a + b * c) + d * (c * a + d * c) = 0 ∧ c * (a * b + b * d) + d * (c * b + d * d) = 1) ↔
    ((a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ a + d = -1) := by
  constructor
  · rintro ⟨h1, h2', h3, h4⟩
    have e1 : ((a+d)^2 - 1) * a - (a + d) = 1 := by linear_combination h1 + (2*a+d)*hdet
    have e2 : ((a+d)^2 - 1) * b = 0 := by linear_combination h2' + b*hdet
    have e3 : ((a+d)^2 - 1) * c = 0 := by linear_combination h3 + c*hdet
    have e4 : ((a+d)^2 - 1) * d - (a + d) = 1 := by linear_combination h4 + (a+2*d)*hdet
    by_cases ht : (a+d)^2 - 1 = 0
    · right; rw [ht] at e1; linear_combination -e1
    · left
      have hb : b = 0 := (mul_eq_zero.1 e2).resolve_left ht
      have hc : c = 0 := (mul_eq_zero.1 e3).resolve_left ht
      have had : a = d := mul_left_cancel₀ ht (by linear_combination e1 - e4)
      subst hb hc had
      have ha2 : (a - 1) * (a + 1) = 0 := by linear_combination hdet
      rcases mul_eq_zero.1 ha2 with h | h
      · have : a = 1 := by linear_combination h
        exact ⟨this, rfl, rfl, this⟩
      · exfalso; apply h2
        have : a = -1 := by linear_combination h
        subst this
        linear_combination -e1
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ht)
    · norm_num
    · have hd : d = -1 - a := by linear_combination ht
      subst hd
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (-(2*a + (-1-a))) * hdet
      · linear_combination (-b) * hdet
      · linear_combination (-c) * hdet
      · linear_combination (-(a + 2*(-1-a))) * hdet

theorem mat_iff (h2 : (2:K) ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det = 1) :
    M ^ 3 = 1 ↔ M = 1 ∨ M 0 0 + M 1 1 = -1 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : K, M = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two M⟩
  rw [Matrix.det_fin_two_of] at hM
  rw [pow_three, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, mul_fin_two, one_fin_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, Fin.isValue]
  have := entries_iff a b c d h2 hM
  tauto

theorem cube_iff (h2 : (2:K) ≠ 0) (A : SpecialLinearGroup (Fin 2) K) :
    A ^ 3 = 1 ↔ A = 1 ∨ (A : Matrix (Fin 2) (Fin 2) K) 0 0 + (A : Matrix (Fin 2) (Fin 2) K) 1 1 = -1 := by
  have e1 : A ^ 3 = 1 ↔ ((A : Matrix (Fin 2) (Fin 2) K)) ^ 3 = 1 := by
    constructor
    · intro h
      have := congrArg (fun B : SpecialLinearGroup (Fin 2) K => (B : Matrix (Fin 2) (Fin 2) K)) h
      simpa using this
    · intro h; apply Subtype.ext; simpa using h
  have e2 : A = 1 ↔ ((A : Matrix (Fin 2) (Fin 2) K)) = 1 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply Subtype.ext; simpa using h
  rw [e1, e2]
  exact mat_iff h2 _ A.2

theorem count_bc (r : K) : (∑ b : K, ∑ c : K, if b * c = r then 1 else 0 : ℕ) =
    (Fintype.card K - 1) + (if r = 0 then Fintype.card K else 0) := by
  rw [Fintype.sum_eq_add_sum_compl 0]
  have h0 : (∑ c : K, if (0:K) * c = r then 1 else 0 : ℕ) = if r = 0 then Fintype.card K else 0 := by
    by_cases hr : r = 0
    · subst hr; simp
    · have : ∀ c : K, ¬ ((0:K) * c = r) := fun c => by rw [zero_mul]; exact Ne.symm hr
      rw [Finset.sum_eq_zero (fun c _ => if_neg (this c))]
      simp [hr]
  have h1 : ∀ b ∈ ({0}ᶜ : Finset K), (∑ c : K, if b * c = r then 1 else 0 : ℕ) = 1 := by
    intro b hb
    have hb' : b ≠ 0 := by simpa using hb
    have : ∀ c, (b * c = r ↔ c = b⁻¹ * r) := fun c => by
      constructor
      · intro h; rw [← h]; field_simp
      · intro h; rw [h]; field_simp
    simp_rw [this]
    simp
  rw [sum_congr rfl h1, h0, sum_const, card_compl, card_singleton, smul_eq_mul, mul_one]
  ring


theorem card_tr (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) :
    Nat.card {A : SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      1 + (univ.filter (fun x : K × K × K => x.1 * (-1 - x.1) - x.2.1 * x.2.2 = 1)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset : univ.filter (fun A : SpecialLinearGroup (Fin 2) K => A ^ 3 = 1) =
      insert 1 (univ.filter (fun A : SpecialLinearGroup (Fin 2) K =>
        (A : Matrix (Fin 2) (Fin 2) K) 0 0 + (A : Matrix (Fin 2) (Fin 2) K) 1 1 = -1)) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_insert, cube_iff h2 A]
  have hnot : (1 : SpecialLinearGroup (Fin 2) K) ∉ univ.filter (fun A : SpecialLinearGroup (Fin 2) K =>
        (A : Matrix (Fin 2) (Fin 2) K) 0 0 + (A : Matrix (Fin 2) (Fin 2) K) 1 1 = -1) := by
    simp only [mem_filter, mem_univ, true_and]
    intro h
    have e : ((1 : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 :=
      Matrix.SpecialLinearGroup.coe_one
    rw [e, one_apply_eq, one_apply_eq] at h
    apply h3; linear_combination h
  rw [hset, card_insert_of_notMem hnot, add_comm]
  congr 1
  refine card_bij' (fun A _ => ((A : Matrix (Fin 2) (Fin 2) K) 0 0, (A : Matrix (Fin 2) (Fin 2) K) 0 1,
      (A : Matrix (Fin 2) (Fin 2) K) 1 0))
    (fun x hx => (⟨!![x.1, x.2.1; x.2.2, -1 - x.1], by
      rw [Matrix.det_fin_two_of]; simpa using hx⟩ : SpecialLinearGroup (Fin 2) K)) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    have hdet := A.2
    rw [Matrix.det_fin_two] at hdet
    have hd : (A : Matrix (Fin 2) (Fin 2) K) 1 1 = -1 - (A : Matrix (Fin 2) (Fin 2) K) 0 0 := by
      linear_combination hA
    rw [← hd]; exact hdet
  · intro x hx
    exact mem_filter.2 ⟨mem_univ _, by show x.1 + (-1 - x.1) = -1; ring⟩
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    apply Subtype.ext
    have hd : (A : Matrix (Fin 2) (Fin 2) K) 1 1 = -1 - (A : Matrix (Fin 2) (Fin 2) K) 0 0 := by
      linear_combination hA
    show !![_, _; _, _] = (A : Matrix (Fin 2) (Fin 2) K)
    rw [hd.symm]
    exact (Matrix.eta_fin_two _).symm
  · intro x hx
    rfl

theorem card_S :
    (univ.filter (fun x : K × K × K => x.1 * (-1 - x.1) - x.2.1 * x.2.2 = 1)).card =
      Fintype.card K * (Fintype.card K - 1) +
        Fintype.card K * (univ.filter (fun a : K => a ^ 2 + a + 1 = 0)).card := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ a : K, (∑ b : K, ∑ c : K, if a * (-1 - a) - b * c = 1 then 1 else 0 : ℕ) =
      (Fintype.card K - 1) + (if a ^ 2 + a + 1 = 0 then Fintype.card K else 0) := by
    intro a
    have : ∀ b c : K, (a * (-1 - a) - b * c = 1 ↔ b * c = -(a ^ 2 + a + 1)) := fun b c => by
      constructor
      · intro h; linear_combination -h
      · intro h; linear_combination -h
    simp_rw [this]
    rw [count_bc]
    congr 1
    simp only [neg_eq_zero]
  rw [sum_congr rfl fun a _ => h1 a, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    ← sum_filter, sum_const, smul_eq_mul, mul_comm (Finset.card _) (Fintype.card K)]

end gen

theorem count_p (p : ℕ) [hp : Fact p.Prime] (h5 : 3 < p) :
    Nat.card {A : SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} =
      1 + p * (p - 1) + p * (univ.filter (fun a : ZMod p => a ^ 2 + a + 1 = 0)).card := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  rw [card_tr h2 h3, card_S, ZMod.card, add_assoc]

theorem R_zero (p : ℕ) [hp : Fact p.Prime] (h5 : 3 < p) (hmod : p % 3 = 2) :
    (univ.filter (fun a : ZMod p => a ^ 2 + a + 1 = 0)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro a _ ha
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have ha1 : a ≠ 1 := by rintro rfl; apply h3; linear_combination ha
  have ha3 : a ^ 3 = 1 := by linear_combination (a - 1) * ha
  set u := Units.mk0 a ha0
  have hu3 : u ^ 3 = 1 := Units.ext (by simp [u, ha3])
  have hu1 : u ≠ 1 := fun h => ha1 (by simpa [u] using congrArg Units.val h)
  have hord : orderOf u = 3 := orderOf_eq_prime hu3 hu1
  have hdvd := orderOf_dvd_card (x := u)
  rw [hord, ZMod.card_units] at hdvd
  omega

theorem R_pos (p : ℕ) [hp : Fact p.Prime] (h5 : 3 < p) (hmod : p % 3 = 1) :
    1 ≤ (univ.filter (fun a : ZMod p => a ^ 2 + a + 1 = 0)).card := by
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have hu3 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have hu1 : u ≠ 1 := by rintro rfl; rw [orderOf_one] at hu; norm_num at hu
  have ha3 : (u : ZMod p) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hu3, Units.val_one]
  have ha1 : (u : ZMod p) - 1 ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hu1; exact Units.ext h
  have hroot : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
    have : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      linear_combination ha3
    exact (mul_eq_zero.1 this).resolve_left ha1
  apply card_pos.2
  exact ⟨u, mem_filter.2 ⟨mem_univ _, hroot⟩⟩


theorem X_main :
    ¬ ∃ (P : Polynomial ℝ) (N : ℕ),
      ∀ (K : Type) [Field K] [Fintype K],
        N < ringChar K →
        (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} : ℝ) =
          P.eval (Fintype.card K : ℝ) := by
  rintro ⟨P, N, hP⟩
  have hval : ∀ (p : ℕ) [hp : Fact p.Prime], max N 3 < p →
      P.eval (p : ℝ) = 1 + (p : ℝ) * ((p : ℝ) - 1) +
        (p : ℝ) * @card (ZMod p) (univ.filter (fun a : ZMod p => a ^ 2 + a + 1 = 0)) := by
    intro p hp hlt
    have h := hP (ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
    rw [count_p p (by omega), ZMod.card] at h
    rw [← h]
    have : 1 ≤ p := hp.out.one_lt.le
    push_cast [Nat.cast_sub this]
    ring
  set Q : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.X + 1 with hQ
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨p, hpgt, hpp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 3)
      (a := 2) (isUnit_iff_exists_inv.2 ⟨2, by decide⟩) (max (max N 3) ⌈B⌉₊)
    have hmod : p % 3 = 2 := by
      have : ((p : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by rw [hpmod]; rfl
      exact (ZMod.natCast_eq_natCast_iff' p 2 3).1 this
    haveI := Fact.mk hpp
    have hp_in : (p : ℝ) ∈ {x | Polynomial.eval x P = Polynomial.eval x Q} := by
      simp only [Set.mem_ofPred_eq]
      rw [hval p (by omega), R_zero p (by omega) hmod, hQ]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      push_cast
      ring
    have h1 := hB hp_in
    have h2 : (⌈B⌉₊ : ℝ) < p := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hpgt)
    linarith [Nat.le_ceil B]
  obtain ⟨p, hpgt, hpp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 3)
    (a := 1) isUnit_one (max N 3)
  have hmod : p % 3 = 1 := by
    have : ((p : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) := by rw [hpmod]; rfl
    exact (ZMod.natCast_eq_natCast_iff' p 1 3).1 this
  haveI := Fact.mk hpp
  have h1 := hval p hpgt
  have hR := R_pos p (by omega) hmod
  rw [hPQ, hQ] at h1
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hR' : (1 : ℝ) ≤ (@card (ZMod p) (univ.filter (fun a : ZMod p => a ^ 2 + a + 1 = 0)) : ℝ) := by
    exact_mod_cast hR
  nlinarith

end OMA.X_mo_397393

theorem OMA.solution : type_of% @OMA.S_mo_397393.main := OMA.X_mo_397393.X_main
