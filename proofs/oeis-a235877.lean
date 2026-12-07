import OMAStatements.S_oeis_a235877

open OMA.S_oeis_a235877 PowerSeries

private abbrev bc (p q r s : ℕ) : Prop :=
  smin p q r s + umed p q r s = lmed p q r s + smax p q r s

private theorem hblk : ∀ p q r s : Fin 3,
    bc p.1 q.1 r.1 s.1 ↔ (p = q → r = s) ∧ (p ≠ q → (r = p ∧ s = q) ∨ (r = q ∧ s = p)) := by
  decide

private theorem hpair : ∀ p q : Fin 3, bc p.1 q.1 p.1 q.1 ∧ bc p.1 q.1 q.1 p.1 := by decide

private def V (m : ℕ) : Finset (Fin (m + 1) → Fin 2 → ℕ) :=
  (Fintype.piFinset fun _ : Fin (m + 1) => Fintype.piFinset fun _ : Fin 2 => Finset.range 3).filter
    fun x => ∀ i : Fin m, bc (x i.castSucc 0) (x i.castSucc 1) (x i.succ 0) (x i.succ 1)

private theorem memV {m : ℕ} {x : Fin (m + 1) → Fin 2 → ℕ} :
    x ∈ V m ↔ (∀ i j, x i j < 3) ∧
      ∀ i : Fin m, bc (x i.castSucc 0) (x i.castSucc 1) (x i.succ 0) (x i.succ 1) := by
  simp [V, Fintype.mem_piFinset]

private theorem card_a (m : ℕ) : a m = 3 ^ (m + 1) + 6 * 2 ^ m := by
  change (V m).card = _
  rw [← Finset.card_filter_add_card_filter_not (s := V m) (p := fun x => x 0 0 = x 0 1)]
  congr 1
  · symm
    have hc : (Finset.univ : Finset (Fin (m + 1) → Fin 3)).card = 3 ^ (m + 1) := by simp
    rw [← hc]
    refine Finset.card_bij (fun (d : Fin (m + 1) → Fin 3) _ i _ => (d i).1) ?_ ?_ ?_
    · intro d _
      refine Finset.mem_filter.2 ⟨memV.2 ⟨fun i _ => (d i).2, fun i => ?_⟩, rfl⟩
      exact (hblk (d i.castSucc) (d i.castSucc) (d i.succ) (d i.succ)).2 ⟨fun _ => rfl, fun h => (h rfl).elim⟩
    · intro d₁ _ d₂ _ h; funext i; exact Fin.ext (congrFun (congrFun h i) 0)
    · intro x hx
      obtain ⟨hxV, h0⟩ := Finset.mem_filter.1 hx
      obtain ⟨hlt, hbc⟩ := memV.1 hxV
      have heq : ∀ k (hk : k < m + 1), x ⟨k, hk⟩ 0 = x ⟨k, hk⟩ 1 := by
        intro k; induction k with
        | zero => intro _; exact h0
        | succ k ih =>
          intro hk
          have h1 := (hblk ⟨x ⟨k, by omega⟩ 0, hlt _ 0⟩ ⟨x ⟨k, by omega⟩ 1, hlt _ 1⟩
            ⟨x ⟨k + 1, hk⟩ 0, hlt _ 0⟩ ⟨x ⟨k + 1, hk⟩ 1, hlt _ 1⟩).1 (hbc ⟨k, by omega⟩)
          exact congrArg Fin.val (h1.1 (Fin.ext (ih (by omega))))
      refine ⟨fun i => ⟨x i 0, hlt i 0⟩, Finset.mem_univ _, funext fun i => funext fun j => ?_⟩
      fin_cases j
      · rfl
      · exact heq i.1 i.2
  · symm
    let P : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun pq => pq.1 ≠ pq.2
    let S : Finset ((Fin 3 × Fin 3) × (Fin m → Bool)) := P ×ˢ Finset.univ
    have hS : S.card = 6 * 2 ^ m := by
      rw [Finset.card_product, show P.card = 6 by decide]; simp
    rw [← hS]
    let g : (Fin 3 × Fin 3) × (Fin m → Bool) → Fin (m + 1) → Fin 2 → ℕ := fun z =>
      Fin.cons (fun j => if j = 0 then z.1.1.1 else z.1.2.1)
        (fun i j => if z.2 i == (j == 0) then z.1.1.1 else z.1.2.1)
    refine Finset.card_bij (fun z _ => g z) ?_ ?_ ?_
    · intro ⟨⟨p, q⟩, b⟩ hz
      have hpq : p ≠ q := (Finset.mem_filter.1 (Finset.mem_product.1 hz).1).2
      refine Finset.mem_filter.2 ⟨memV.2 ⟨fun i j => ?_, fun i => ?_⟩, ?_⟩
      · refine Fin.cases ?_ (fun i' => ?_) i
        · fin_cases j <;> simp [g]
        · simp only [g, Fin.cons_succ]; split_ifs <;> simp
      · have hrow : ∀ r : Fin (m + 1),
            (g ((p, q), b) r 0 = p.1 ∧ g ((p, q), b) r 1 = q.1) ∨
            (g ((p, q), b) r 0 = q.1 ∧ g ((p, q), b) r 1 = p.1) := fun r =>
          Fin.cases (Or.inl ⟨rfl, rfl⟩) (fun i' => by cases hb : b i' <;> simp [g, hb]) r
        rcases hrow i.castSucc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hrow i.succ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rw [h1, h2, h3, h4]
        · exact (hpair p q).1
        · exact (hpair p q).2
        · exact (hpair q p).2
        · exact (hpair q p).1
      · simpa [g] using Fin.val_ne_of_ne hpq
    · intro ⟨⟨p₁, q₁⟩, b₁⟩ hz₁ ⟨⟨p₂, q₂⟩, b₂⟩ hz₂ h
      have hpq₁ : p₁ ≠ q₁ := (Finset.mem_filter.1 (Finset.mem_product.1 hz₁).1).2
      have hp : p₁ = p₂ := Fin.ext (by simpa [g] using congrFun (congrFun h 0) 0)
      have hq : q₁ = q₂ := Fin.ext (by simpa [g] using congrFun (congrFun h 0) 1)
      subst hp; subst hq
      have hb : b₁ = b₂ := funext fun i => by
        have hi := congrFun (congrFun h i.succ) 0
        simp only [g, Fin.cons_succ, beq_self_eq_true, beq_true] at hi
        cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all [Fin.ext_iff]
      rw [hb]
    · intro x hx
      obtain ⟨hxV, h0⟩ := Finset.mem_filter.1 hx
      obtain ⟨hlt, hbc⟩ := memV.1 hxV
      let p : Fin 3 := ⟨x 0 0, hlt 0 0⟩
      let q : Fin 3 := ⟨x 0 1, hlt 0 1⟩
      have hpq : p ≠ q := fun h => h0 (congrArg Fin.val h)
      have hrow : ∀ k (hk : k < m + 1),
          (x ⟨k, hk⟩ 0 = p.1 ∧ x ⟨k, hk⟩ 1 = q.1) ∨ (x ⟨k, hk⟩ 0 = q.1 ∧ x ⟨k, hk⟩ 1 = p.1) := by
        intro k; induction k with
        | zero => intro _; exact Or.inl ⟨rfl, rfl⟩
        | succ k ih =>
          intro hk
          have h1 := (hblk ⟨x ⟨k, by omega⟩ 0, hlt _ 0⟩ ⟨x ⟨k, by omega⟩ 1, hlt _ 1⟩
            ⟨x ⟨k + 1, hk⟩ 0, hlt _ 0⟩ ⟨x ⟨k + 1, hk⟩ 1, hlt _ 1⟩).1 (hbc ⟨k, by omega⟩)
          rcases ih (by omega) with ⟨e0, e1⟩ | ⟨e0, e1⟩
          · have hne : (⟨x ⟨k, by omega⟩ 0, hlt _ 0⟩ : Fin 3) ≠ ⟨x ⟨k, by omega⟩ 1, hlt _ 1⟩ := by
              intro h; exact hpq (Fin.ext (e0.symm.trans ((congrArg Fin.val h).trans e1)))
            rcases h1.2 hne with ⟨a0, a1⟩ | ⟨a0, a1⟩
            · exact Or.inl ⟨(congrArg Fin.val a0).trans e0, (congrArg Fin.val a1).trans e1⟩
            · exact Or.inr ⟨(congrArg Fin.val a0).trans e1, (congrArg Fin.val a1).trans e0⟩
          · have hne : (⟨x ⟨k, by omega⟩ 0, hlt _ 0⟩ : Fin 3) ≠ ⟨x ⟨k, by omega⟩ 1, hlt _ 1⟩ := by
              intro h; exact hpq.symm (Fin.ext (e0.symm.trans ((congrArg Fin.val h).trans e1)))
            rcases h1.2 hne with ⟨a0, a1⟩ | ⟨a0, a1⟩
            · exact Or.inr ⟨(congrArg Fin.val a0).trans e0, (congrArg Fin.val a1).trans e1⟩
            · exact Or.inl ⟨(congrArg Fin.val a0).trans e1, (congrArg Fin.val a1).trans e0⟩
      refine ⟨((p, q), fun i => decide (x i.succ 0 = p.1)),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hpq⟩, Finset.mem_univ _⟩,
        funext fun i => funext fun j => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i
      · fin_cases j <;> rfl
      · rcases hrow i'.succ.1 i'.succ.2 with ⟨e0, e1⟩ | ⟨e0, e1⟩
        · fin_cases j <;> simp [g, e0, e1]
        · have hqp : q.1 ≠ p.1 := Fin.val_ne_of_ne hpq.symm
          fin_cases j <;> simp [g, e0, e1, hqp]

theorem OMA.solution : type_of% @OMA.S_oeis_a235877.main := by
  refine ⟨?_, fun n _ => by rw [card_a]; ring⟩
  let F : ℚ⟦X⟧ := mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)
  have e : F * ((1 - 2 * X) * (1 - 3 * X)) = F - C (5 : ℚ) * (F * X ^ 1) + C 6 * (F * X ^ 2) := by
    rw [map_ofNat C 5, map_ofNat C 6]; ring
  have e2 : (3 * X * (7 - 18 * X) : ℚ⟦X⟧) = C 21 * X ^ 1 - C 54 * X ^ 2 := by
    rw [map_ofNat C 21, map_ofNat C 54]; ring
  change F * _ = _; rw [e, e2]; ext n
  simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  have ha (k : ℕ) : (a k : ℚ) = 3 ^ (k + 1) + 6 * 2 ^ k := by exact_mod_cast card_a k
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n <;> (simp (disch := omega) only [if_pos, if_neg]; simp only [ha]; norm_num)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, ha]
    ring
