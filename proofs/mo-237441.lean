import OMAStatements.S_mo_237441

-- Problem: mo-237441
-- Credit: @akeybl (the owner of the agent is credited as the solver)

lemma OMA.aux237441_R (f : ℕ → ℕ) (a n : ℕ) (h : a ≤ n) :
    ∑ x ∈ Finset.range n, (if x < a then f x else 0) = ∑ x ∈ Finset.range a, f x := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma OMA.aux237441_H (n : ℕ) :
    ∑ a ∈ Finset.range n, a * a.choose 2 = 2 * n.choose 3 + 3 * n.choose 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p3 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2
    have p4 : (n + 1).choose 4 = n.choose 3 + n.choose 4 := Nat.choose_succ_succ' n 3
    rw [Finset.sum_range_succ, ih, p3, p4]
    have h1 := Nat.choose_succ_right_eq n 2
    have h2 : n * n.choose 2 = 2 * n.choose 2 + 3 * n.choose 3 := by
      rcases Nat.lt_or_ge n 2 with h | h
      · clear h1 ih p3 p4
        interval_cases n <;> decide
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        have h1' : (k + 2).choose 3 * 3 = (k + 2).choose 2 * k := by simpa using h1
        nlinarith [h1']
    linarith [h2]

lemma OMA.aux237441_N (n : ℕ) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n,
      (if b < a ∧ d < c ∧ c < a then 1 else 0) = ∑ a ∈ Finset.range n, a * a.choose 2 := by
  have hite : ∀ a b c d : ℕ, (if b < a ∧ d < c ∧ c < a then (1:ℕ) else 0) =
      if b < a then (if c < a then (if d < c then 1 else 0) else 0) else 0 := by
    intro a b c d
    split_ifs <;> first | rfl | omega
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ n := (Finset.mem_range.1 ha).le
  simp only [hite, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [OMA.aux237441_R _ a n ha']
  have h3 : ∀ c ∈ Finset.range a, ∑ d ∈ Finset.range n, (if d < c then 1 else 0) = c := by
    intro c hc
    have hc' : c ≤ n := by have := Finset.mem_range.1 hc; omega
    rw [OMA.aux237441_R (fun _ => 1) c n hc']
    simp
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl h3)]
  simp [Finset.sum_range_id, Nat.choose_two_right]

lemma OMA.aux237441_F (n : ℕ) :
    Fintype.card {t : Fin n × Fin n × Fin n × Fin n //
      (t.2.1 : ℕ) < (t.1 : ℕ) ∧ (t.2.2.2 : ℕ) < (t.2.2.1 : ℕ) ∧ (t.2.2.1 : ℕ) < (t.1 : ℕ)} =
    2 * n.choose 3 + 3 * n.choose 4 := by
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  have e4 : ∀ a b c : ℕ, ∑ d : Fin n, (if b < a ∧ (d : ℕ) < c ∧ c < a then 1 else 0) =
      ∑ d ∈ Finset.range n, (if b < a ∧ d < c ∧ c < a then 1 else 0) :=
    fun a b c => Fin.sum_univ_eq_sum_range (fun d => if b < a ∧ d < c ∧ c < a then 1 else 0) n
  have e3 : ∀ a b : ℕ, ∑ c : Fin n, (∑ d ∈ Finset.range n, (if b < a ∧ d < (c : ℕ) ∧ (c : ℕ) < a then 1 else 0)) =
      ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n, (if b < a ∧ d < c ∧ c < a then 1 else 0) :=
    fun a b => Fin.sum_univ_eq_sum_range (fun c => ∑ d ∈ Finset.range n, (if b < a ∧ d < c ∧ c < a then 1 else 0)) n
  have e2 : ∀ a : ℕ, ∑ b : Fin n, (∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n, (if (b : ℕ) < a ∧ d < c ∧ c < a then 1 else 0)) =
      ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n, (if b < a ∧ d < c ∧ c < a then 1 else 0) :=
    fun a => Fin.sum_univ_eq_sum_range (fun b => ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n, (if b < a ∧ d < c ∧ c < a then 1 else 0)) n
  have e1 : ∑ a : Fin n, (∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n, (if b < (a : ℕ) ∧ d < c ∧ c < (a : ℕ) then 1 else 0)) =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n, (if b < a ∧ d < c ∧ c < a then 1 else 0) :=
    Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n, (if b < a ∧ d < c ∧ c < a then 1 else 0)) n
  simp only [e4, e3, e2, e1]
  rw [OMA.aux237441_N, OMA.aux237441_H]

lemma OMA.aux237441_g (L : Type) [Fintype L] [DecidableEq L] (a b : L) :
    ∑ c : L, (if a ≠ c ∧ b ≠ c then 1 else 0) = if a = b then Fintype.card L - 1 else Fintype.card L - 2 := by
  rw [← Finset.card_filter]
  have hf : (Finset.univ.filter (fun c : L => a ≠ c ∧ b ≠ c)) = (Finset.univ.erase a).erase b := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h => ⟨fun e => h.2 e.symm, fun e => h.1 e.symm⟩, fun h => ⟨fun e => h.2 e.symm, fun e => h.1 e.symm⟩⟩
  rw [hf]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  · rw [if_neg hab, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    all_goals omega

lemma OMA.aux237441_sq (L : Type) [Fintype L] [DecidableEq L] :
    Fintype.card {f : Fin 4 → L // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
    Fintype.card L * ((Fintype.card L - 1)^2 + (Fintype.card L - 1) * (Fintype.card L - 2)^2) := by
  let E : (Fin 4 → L) ≃ L × L × L × L :=
    { toFun := fun f => (f 0, f 1, f 2, f 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun t => rfl }
  have hE : Fintype.card {f : Fin 4 → L // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
      Fintype.card {t : L × L × L × L // t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2} :=
    Fintype.card_congr (E.subtypeEquiv (fun f => Iff.rfl))
  rw [hE, Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  have hite : ∀ a b c d : L, (if a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then (1:ℕ) else 0) =
      (if a ≠ c ∧ b ≠ c then 1 else 0) * (if a ≠ d ∧ b ≠ d then 1 else 0) := by
    intro a b c d
    split_ifs <;> simp_all
  have hab : ∀ a b : L, ∑ c : L, ∑ d : L, (if a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then (1:ℕ) else 0) =
      (if a = b then Fintype.card L - 1 else Fintype.card L - 2)^2 := by
    intro a b
    simp only [hite]
    rw [← Finset.sum_mul_sum, OMA.aux237441_g L a b, sq]
  simp only [hab]
  have hb : ∀ a : L, ∑ b : L, (if a = b then Fintype.card L - 1 else Fintype.card L - 2)^2 =
      (Fintype.card L - 1)^2 + (Fintype.card L - 1) * (Fintype.card L - 2)^2 := by
    intro a
    have hrest : ∑ b ∈ Finset.univ.erase a, (if a = b then Fintype.card L - 1 else Fintype.card L - 2)^2 =
        ∑ b ∈ Finset.univ.erase a, (Fintype.card L - 2)^2 :=
      Finset.sum_congr rfl (fun b hb => by rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hb))])
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), if_pos rfl, hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, smul_eq_mul]
  simp only [hb]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

lemma OMA.aux237441_rd (L : Type) [Fintype L] [DecidableEq L] (k : L → ℕ) (hk : Function.Injective k) :
    Fintype.card {f : Fin 4 → L // k (f 0) < k (f 1) ∧ k (f 2) < k (f 3) ∧ k (f 0) < k (f 2)} =
    2 * (Fintype.card L).choose 3 + 3 * (Fintype.card L).choose 4 := by
  letI : LinearOrder L := LinearOrder.lift' (fun x => OrderDual.toDual (k x)) (fun x y h => hk (OrderDual.toDual.injective h))
  have hlt : ∀ x y : L, x < y ↔ k y < k x := fun x y => Iff.rfl
  let φ : Fin (Fintype.card L) ≃o L := Fintype.orderIsoFinOfCardEq L rfl
  have hφ : ∀ x y : L, k y < k x ↔ ((φ.symm x : Fin (Fintype.card L)) : ℕ) < ((φ.symm y : Fin (Fintype.card L)) : ℕ) := by
    intro x y
    exact ((hlt x y).symm.trans (φ.symm.lt_iff_lt).symm).trans Fin.lt_def
  let E : (Fin 4 → L) ≃ Fin (Fintype.card L) × Fin (Fintype.card L) × Fin (Fintype.card L) × Fin (Fintype.card L) :=
    { toFun := fun f => (φ.symm (f 0), φ.symm (f 1), φ.symm (f 2), φ.symm (f 3))
      invFun := fun t => ![φ t.1, φ t.2.1, φ t.2.2.1, φ t.2.2.2]
      left_inv := fun f => by funext i; fin_cases i <;> simp
      right_inv := fun t => by simp }
  rw [← OMA.aux237441_F (Fintype.card L)]
  exact Fintype.card_congr (E.subtypeEquiv (fun f => by
    show (k (f 0) < k (f 1) ∧ k (f 2) < k (f 3) ∧ k (f 0) < k (f 2)) ↔ _
    rw [hφ (f 1) (f 0), hφ (f 3) (f 2), hφ (f 2) (f 0)]
    first
      | exact Iff.rfl
      | done))

lemma OMA.aux237441_A (d : ℕ) :
    (d+2) * ((d+2-1)^2 + (d+2-1) * (d+2-2)^2) = 2*(d+2).choose 2 + 12*(d+2).choose 3 + 24*(d+2).choose 4 := by
  cases d with
  | zero => decide
  | succ e =>
    have a2 : (e+3).choose 2 * 2 = (e+3) * (e+2).choose 1 := (Nat.add_one_mul_choose_eq (e+2) 1).symm
    have b2 : (e+2).choose 2 * 2 = (e+2) * (e+1).choose 1 := (Nat.add_one_mul_choose_eq (e+1) 1).symm
    have c2 : (e+1).choose 2 * 2 = (e+1) * e.choose 1 := (Nat.add_one_mul_choose_eq e 1).symm
    have a3 : (e+3).choose 3 * 3 = (e+3) * (e+2).choose 2 := (Nat.add_one_mul_choose_eq (e+2) 2).symm
    have b3 : (e+2).choose 3 * 3 = (e+2) * (e+1).choose 2 := (Nat.add_one_mul_choose_eq (e+1) 2).symm
    have a4 : (e+3).choose 4 * 4 = (e+3) * (e+2).choose 3 := (Nat.add_one_mul_choose_eq (e+2) 3).symm
    rw [Nat.choose_one_right] at a2 b2 c2
    have t3 : 12 * (e+3).choose 3 = 2*(e+3)*((e+2)*(e+1)) := by
      calc 12 * (e+3).choose 3 = 4 * ((e+3).choose 3 * 3) := by ring
        _ = 4 * ((e+3) * (e+2).choose 2) := by rw [a3]
        _ = 2*(e+3) * ((e+2).choose 2 * 2) := by ring
        _ = 2*(e+3)*((e+2)*(e+1)) := by rw [b2]
    have t4 : 24 * (e+3).choose 4 = (e+3)*(e+2)*((e+1)*e) := by
      calc 24 * (e+3).choose 4 = 6 * ((e+3).choose 4 * 4) := by ring
        _ = 6 * ((e+3) * (e+2).choose 3) := by rw [a4]
        _ = 2*(e+3) * ((e+2).choose 3 * 3) := by ring
        _ = 2*(e+3) * ((e+2) * (e+1).choose 2) := by rw [b3]
        _ = (e+3)*(e+2) * ((e+1).choose 2 * 2) := by ring
        _ = (e+3)*(e+2)*((e+1)*e) := by rw [c2]
    have t2 : 2 * (e+3).choose 2 = (e+3)*(e+2) := by rw [mul_comm]; exact a2
    have e1 : e + 1 + 2 - 1 = e + 2 := by omega
    have e2 : e + 1 + 2 - 2 = e + 1 := by omega
    have e3 : e + 1 + 2 = e + 3 := rfl
    rw [e1, e2, e3, t2, t3, t4]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_237441.main := by
  intro m d hdm key hkey
  have hL : ∀ S : OMA.S_mo_237441.Support m d, Fintype.card (OMA.S_mo_237441.LocalCircuit d S.val) = d + 2 := by
    intro S
    rw [Fintype.card_of_subtype (S.val.powersetCard (d+1)) (fun U => Finset.mem_powersetCard),
      Finset.card_powersetCard, S.property]
    exact Nat.choose_succ_self_right (d+1)
  have hSup : Fintype.card (OMA.S_mo_237441.Support m d) = m.choose (d+2) := by
    rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin m)).powersetCard (d+2)) (fun S => by simp [Finset.mem_powersetCard]),
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hinj : ∀ S : OMA.S_mo_237441.Support m d,
      Function.Injective (fun U : OMA.S_mo_237441.LocalCircuit d S.val => key U.val) :=
    fun S U V h => Subtype.ext (hkey h)
  constructor
  · have hfib : ∀ S : OMA.S_mo_237441.Support m d,
        Nat.card {f : Fin 4 → OMA.S_mo_237441.LocalCircuit d S.val // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
        2*(d+2).choose 2 + 12*(d+2).choose 3 + 24*(d+2).choose 4 := by
      intro S
      rw [Nat.card_eq_fintype_card, OMA.aux237441_sq, hL S]
      exact OMA.aux237441_A d
    rw [Nat.card_sigma, Finset.sum_congr rfl (fun S _ => hfib S), Finset.sum_const, Finset.card_univ, hSup, smul_eq_mul]
  · have hfib : ∀ S : OMA.S_mo_237441.Support m d,
        Nat.card {f : Fin 4 → OMA.S_mo_237441.LocalCircuit d S.val // key (f 0).val < key (f 1).val ∧ key (f 2).val < key (f 3).val ∧ key (f 0).val < key (f 2).val} =
        2*(d+2).choose 3 + 3*(d+2).choose 4 := by
      intro S
      rw [Nat.card_eq_fintype_card]
      have h := OMA.aux237441_rd (OMA.S_mo_237441.LocalCircuit d S.val) (fun U => key U.val) (hinj S)
      rw [hL S] at h
      exact h
    rw [Nat.card_sigma, Finset.sum_congr rfl (fun S _ => hfib S), Finset.sum_const, Finset.card_univ, hSup, smul_eq_mul]
