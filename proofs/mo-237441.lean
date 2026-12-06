import OMAStatements.S_mo_237441

/-!
# Counting square and round cross-ratio symbols for the uniform matroid

We prove `OMA.S_mo_237441.main`: for `d ≤ m` and any injective `key : Finset (Fin m) → ℕ`,
- `Nat.card (SquareSymbols m d) = m.choose (d + 2) * (2*(d+2).choose 2 + 12*(d+2).choose 3 + 24*(d+2).choose 4)`,
- `Nat.card (RoundSymbols m d key) = m.choose (d + 2) * (2*(d+2).choose 3 + 3*(d+2).choose 4)`.

We identify `Support m d` with `(Finset.univ : Finset (Fin m)).powersetCard (d + 2)`,
and for each support `S` identify `LocalCircuit d S` with `S` (and `Fin (d + 2)` via
`Finset.equivFinOfCardEq`, or order-preservingly via `Finset.orderIsoOfFin` for `RoundSymbols`).
-/

open OMA.S_mo_237441

namespace OMA.P_mo_237441

private lemma card_support (m d : ℕ) :
    Nat.card (Support m d) = m.choose (d + 2) := by
  let e : Support m d ≃ (Finset.univ : Finset (Fin m)).powersetCard (d + 2) :=
    { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def localCircuitEquivSupport {m d : ℕ} (S : Support m d) :
    S.1 ≃ LocalCircuit d S.1 :=
  { toFun := fun x => ⟨S.1.erase x.1, Finset.erase_subset _ _,
      by rw [Finset.card_erase_of_mem x.2, S.2]; omega⟩
    invFun := fun U => by
      have hcard : (S.1 \ U.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset U.2.1, S.2, U.2.2]
        omega
      let x := Classical.choose (Finset.card_eq_one.mp hcard)
      have hx : S.1 \ U.1 = {x} := Classical.choose_spec (Finset.card_eq_one.mp hcard)
      have hx_mem : x ∈ S.1 \ U.1 := by rw [hx]; exact Finset.mem_singleton_self x
      exact ⟨x, (Finset.mem_sdiff.mp hx_mem).1⟩
    left_inv := fun x => by
      dsimp only
      have hcard : (S.1 \ S.1.erase x.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.erase_subset _ _), S.2,
          Finset.card_erase_of_mem x.2, S.2]
        omega
      let y := Classical.choose (Finset.card_eq_one.mp hcard)
      have hy : S.1 \ S.1.erase x.1 = {y} := Classical.choose_spec (Finset.card_eq_one.mp hcard)
      have hxy : S.1 \ S.1.erase x.1 = {x.1} := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hnot⟩
          by_contra hzx
          exact hnot ⟨hzx, hz⟩
        · rintro rfl
          exact ⟨x.2, fun h => h.1 rfl⟩
      have hsing : ({y} : Finset (Fin m)) = {x.1} := hy.symm.trans hxy
      exact Subtype.ext (Finset.singleton_injective hsing)
    right_inv := fun U => by
      dsimp only
      have hcard : (S.1 \ U.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset U.2.1, S.2, U.2.2]
        omega
      let x := Classical.choose (Finset.card_eq_one.mp hcard)
      have hx : S.1 \ U.1 = {x} := Classical.choose_spec (Finset.card_eq_one.mp hcard)
      have hsub : U.1 ⊆ S.1.erase x := by
        intro z hz
        rw [Finset.mem_erase]
        refine ⟨?_, U.2.1 hz⟩
        intro hzx
        subst hzx
        have hx_mem : x ∈ S.1 \ U.1 := by rw [hx]; exact Finset.mem_singleton_self x
        exact (Finset.mem_sdiff.mp hx_mem).2 hz
      have hcard_le : (S.1.erase x).card ≤ U.1.card := by
        have hxS : x ∈ S.1 := by
          have : x ∈ S.1 \ U.1 := by rw [hx]; exact Finset.mem_singleton_self x
          exact (Finset.mem_sdiff.mp this).1
        rw [Finset.card_erase_of_mem hxS, S.2, U.2.2]
        omega
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard_le).symm }

private noncomputable def localCircuitEquivFin {m d : ℕ} (S : Support m d) :
    LocalCircuit d S.1 ≃ Fin (d + 2) :=
  (localCircuitEquivSupport S).symm.trans (S.1.equivFinOfCardEq S.2)

private lemma card_ne_two (k : ℕ) (a b : Fin k) :
    Nat.card {c : Fin k // c ≠ a ∧ c ≠ b} = if a = b then k - 1 else k - 2 := by
  let s : Finset (Fin k) := (Finset.univ.erase a).erase b
  let e : {c : Fin k // c ≠ a ∧ c ≠ b} ≃ s :=
    { toFun := fun c => ⟨c.1, Finset.mem_erase.mpr ⟨c.2.2, Finset.mem_erase.mpr ⟨c.2.1, Finset.mem_univ _⟩⟩⟩
      invFun := fun c => ⟨c.1, (Finset.mem_erase.mp (Finset.mem_erase.mp c.2).2).1,
        (Finset.mem_erase.mp c.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  by_cases hab : a = b
  · subst hab
    dsimp only [s]
    rw [if_pos rfl, Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · dsimp only [s]
    rw [if_neg hab, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega

private lemma square_fiber_card (k : ℕ) :
    Nat.card {f : Fin 4 → Fin k // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
      2 * k.choose 2 + 12 * k.choose 3 + 24 * k.choose 4 := by
  let e : {f : Fin 4 → Fin k // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} ≃
      Σ ab : Fin k × Fin k,
        {c : Fin k // c ≠ ab.1 ∧ c ≠ ab.2} × {d : Fin k // d ≠ ab.1 ∧ d ≠ ab.2} :=
    { toFun := fun f =>
        ⟨(f.1 0, f.1 1), ⟨f.1 2, f.2.1.symm, f.2.2.2.1.symm⟩,
          ⟨f.1 3, f.2.2.1.symm, f.2.2.2.2.symm⟩⟩
      invFun := fun x =>
        ⟨![x.1.1, x.1.2, x.2.1.1, x.2.2.1],
          x.2.1.2.1.symm, x.2.2.2.1.symm, x.2.1.2.2.symm, x.2.2.2.2.symm⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext i
        fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hterm : ∀ ab : Fin k × Fin k,
      Nat.card ({c : Fin k // c ≠ ab.1 ∧ c ≠ ab.2} × {d : Fin k // d ≠ ab.1 ∧ d ≠ ab.2}) =
        if ab.1 = ab.2 then (k - 1) ^ 2 else (k - 2) ^ 2 := by
    intro ab
    rw [Nat.card_prod, card_ne_two]
    split_ifs <;> ring
  simp_rw [hterm]
  have hsum : (∑ ab : Fin k × Fin k, if ab.1 = ab.2 then (k - 1) ^ 2 else (k - 2) ^ 2) =
      k * (k - 1) ^ 2 + (k * k - k) * (k - 2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a : Fin k,
        (∑ b : Fin k, if a = b then (k - 1) ^ 2 else (k - 2) ^ 2) =
          (k - 1) ^ 2 + (k - 1) * (k - 2) ^ 2 := by
      intro a
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      have hrest : ∀ b ∈ Finset.univ.erase a,
          (if a = b then (k - 1) ^ 2 else (k - 2) ^ 2) = (k - 2) ^ 2 := by
        intro b hb
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hb).1)]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hm : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
        rw [mul_add, mul_one, Nat.add_sub_cancel]
      rw [hm]
      ring
  rw [hsum]
  rcases k with _ | _ | _ | m
  · decide
  · decide
  · decide
  · have h2 : 2 * (m + 3).choose 2 = (m + 3).descFactorial 2 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; simp [Nat.factorial]
    have h3 : 6 * (m + 3).choose 3 = (m + 3).descFactorial 3 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; simp [Nat.factorial]
    have h4 : 24 * (m + 3).choose 4 = (m + 3).descFactorial 4 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; simp [Nat.factorial]
    have hd2 : (m + 3).descFactorial 2 = (m + 3) * (m + 2) := by
      simp [Nat.descFactorial_succ]; ring
    have hd3 : (m + 3).descFactorial 3 = (m + 3) * (m + 2) * (m + 1) := by
      simp [Nat.descFactorial_succ]; ring
    have hd4 : (m + 3).descFactorial 4 = (m + 3) * (m + 2) * (m + 1) * m := by
      simp [Nat.descFactorial_succ]; ring
    have h12 : 12 * (m + 3).choose 3 = 2 * (6 * (m + 3).choose 3) := by ring
    rw [h12, h2, h3, h4, hd2, hd3, hd4]
    have hsub1 : m + 3 - 1 = m + 2 := by omega
    have hsub2 : m + 3 - 2 = m + 1 := by omega
    have hsub3 : (m + 3) * (m + 3) - (m + 3) = (m + 3) * (m + 2) :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [hsub1, hsub2, hsub3]
    ring

private noncomputable def orderEquivFin {α : Type*} [Fintype α] (φ : α → ℕ) (hφ : Function.Injective φ) :
    {e : α ≃ Fin (Fintype.card α) // ∀ x y, φ x < φ y ↔ e x < e y} := by
  let S : Finset ℕ := Finset.univ.image φ
  have hcard : S.card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hφ, Finset.card_univ]
  let o : Fin (Fintype.card α) ≃o S := S.orderIsoOfFin hcard
  let eS : α ≃ S :=
    { toFun := fun x => ⟨φ x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
      invFun := fun s => Classical.choose (Finset.mem_image.mp s.2)
      left_inv := fun x => by
        dsimp only
        apply hφ
        exact (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem φ (Finset.mem_univ x)))).2
      right_inv := fun s => by
        dsimp only
        ext
        exact (Classical.choose_spec (Finset.mem_image.mp s.2)).2 }
  refine ⟨eS.trans o.symm.toEquiv, fun x y => ?_⟩
  change φ x < φ y ↔ o.symm (eS x) < o.symm (eS y)
  rw [o.symm.lt_iff_lt]
  rfl

private lemma card_lt_pairs (j : ℕ) :
    Nat.card {p : Fin j × Fin j // p.1 < p.2} = j.choose 2 := by
  induction j with
  | zero =>
    have : IsEmpty {p : Fin 0 × Fin 0 // p.1 < p.2} := ⟨fun p => Fin.elim0 p.1.1⟩
    simp
  | succ m ih =>
    let e : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} ≃
        {p : Fin m × Fin m // p.1 < p.2} ⊕ Fin m :=
      { toFun := fun p =>
          if h : p.1.2.val < m then
            Sum.inl ⟨(⟨p.1.1.val, lt_trans p.2 h⟩, ⟨p.1.2.val, h⟩), p.2⟩
          else
            Sum.inr ⟨p.1.1.val, by have hp1 := p.2; have hlt := p.1.2.isLt; omega⟩
        invFun := fun s => match s with
          | Sum.inl p => ⟨(Fin.castSucc p.1.1, Fin.castSucc p.1.2), p.2⟩
          | Sum.inr a => ⟨(Fin.castSucc a, Fin.last m), a.isLt⟩
        left_inv := fun p => by
          dsimp only
          split_ifs with h
          · apply Subtype.ext; ext <;> rfl
          · have hm : p.1.2.val = m := by have := p.1.2.isLt; omega
            apply Subtype.ext; ext
            · rfl
            · exact hm.symm
        right_inv := fun s => by
          cases s with
          | inl p =>
            simp
          | inr a =>
            simp }
    rw [Nat.card_congr e, Nat.card_sum, ih, Nat.card_fin, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma card_lt_nat (k a : ℕ) (ha : a < k) :
    Nat.card {b : Fin k // a < b.val} = k - 1 - a := by
  let e2 : {b : Fin k // a < b.val} ≃ Fin (k - 1 - a) :=
    { toFun := fun b => ⟨b.1.val - (a + 1), by have hb := b.2; have hlt := b.1.isLt; omega⟩
      invFun := fun j => ⟨⟨a + 1 + j.val, by have := j.isLt; omega⟩, by dsimp; omega⟩
      left_inv := fun b => by apply Subtype.ext; apply Fin.ext; dsimp only; have hb := b.2; omega
      right_inv := fun j => by apply Fin.ext; dsimp; omega }
  rw [Nat.card_congr e2, Nat.card_fin]

private lemma card_ordered_triples_nat (k a : ℕ) (ha : a < k) :
    Nat.card {p : Fin k × Fin k // a < p.1.val ∧ p.1 < p.2} = (k - 1 - a).choose 2 := by
  let e : {p : Fin k × Fin k // a < p.1.val ∧ p.1 < p.2} ≃
      {q : Fin (k - 1 - a) × Fin (k - 1 - a) // q.1 < q.2} :=
    { toFun := fun p => ⟨(⟨p.1.1.val - (a + 1), by have := p.2.1; have := p.2.2; have := p.1.2.isLt; omega⟩,
        ⟨p.1.2.val - (a + 1), by have := p.2.1; have := p.2.2; have := p.1.2.isLt; omega⟩),
        by change p.1.1.val - (a + 1) < p.1.2.val - (a + 1); have := p.2.1; have := p.2.2; omega⟩
      invFun := fun q => ⟨(⟨a + 1 + q.1.1.val, by have := q.1.1.isLt; omega⟩,
        ⟨a + 1 + q.1.2.val, by have := q.1.2.isLt; omega⟩),
        by dsimp; exact ⟨by omega, by exact Nat.add_lt_add_left q.2 (a + 1)⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> have h1 := p.2.1 <;> have h2 := p.2.2 <;> omega
      right_inv := fun q => by
        apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega }
  rw [Nat.card_congr e, card_lt_pairs]

private lemma sum_mul_choose_two (k : ℕ) :
    ∑ j ∈ Finset.range k, j * j.choose 2 = 2 * k.choose 3 + 3 * k.choose 4 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases m with _ | _ | m
    · decide
    · decide
    · rw [show m + 1 + 1 = m + 2 by omega] at ih ⊢
      have hc2 : 2 * (m + 2).choose 2 = (m + 2).descFactorial 2 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; simp [Nat.factorial]
      have hc3 : 6 * (m + 2).choose 3 = (m + 2).descFactorial 3 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; simp [Nat.factorial]
      have hd2 : (m + 2).descFactorial 2 = (m + 2) * (m + 1) := by
        simp [Nat.descFactorial_succ]; ring
      have hd3 : (m + 2).descFactorial 3 = (m + 2) * (m + 1) * m := by
        simp [Nat.descFactorial_succ]; ring
      have h6 : 6 * ((m + 2) * (m + 2).choose 2) =
          6 * (3 * (m + 2).choose 3 + 2 * (m + 2).choose 2) := by
        have hstep : 6 * ((m + 2) * (m + 2).choose 2) = 3 * (m + 2) * (2 * (m + 2).choose 2) := by ring
        have hstep2 : 6 * (3 * (m + 2).choose 3 + 2 * (m + 2).choose 2) =
            3 * (6 * (m + 2).choose 3) + 6 * (2 * (m + 2).choose 2) := by ring
        rw [hstep, hstep2, hc2, hc3, hd2, hd3]
        ring
      have h1 : (m + 2) * (m + 2).choose 2 = 3 * (m + 2).choose 3 + 2 * (m + 2).choose 2 := by omega
      rw [Nat.choose_succ_succ (m + 2) 2, Nat.choose_succ_succ (m + 2) 3]
      change 2 * (m + 2).choose 3 + 3 * (m + 2).choose 4 + (m + 2) * (m + 2).choose 2 =
        2 * ((m + 2).choose 2 + (m + 2).choose 3) + 3 * ((m + 2).choose 3 + (m + 2).choose 4)
      omega

private lemma round_fiber_card (k : ℕ) :
    Nat.card {f : Fin 4 → Fin k // f 0 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 2} =
      2 * k.choose 3 + 3 * k.choose 4 := by
  let e : {f : Fin 4 → Fin k // f 0 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 2} ≃
      Σ a : Fin k, {b : Fin k // a.val < b.val} × {p : Fin k × Fin k // a.val < p.1.val ∧ p.1 < p.2} :=
    { toFun := fun f =>
        ⟨f.1 0, ⟨f.1 1, f.2.1⟩, ⟨(f.1 2, f.1 3), f.2.2.2, f.2.2.1⟩⟩
      invFun := fun x =>
        ⟨![x.1, x.2.1.1, x.2.2.1.1, x.2.2.1.2], x.2.1.2, x.2.2.2.2, x.2.2.2.1⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext i
        fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hterm : ∀ a : Fin k,
      Nat.card ({b : Fin k // a.val < b.val} × {p : Fin k × Fin k // a.val < p.1.val ∧ p.1 < p.2}) =
        (k - 1 - a.val) * (k - 1 - a.val).choose 2 := by
    intro a
    rw [Nat.card_prod, card_lt_nat k a.val a.isLt, card_ordered_triples_nat k a.val a.isLt]
  simp_rw [hterm]
  have hrev : (∑ a : Fin k, (k - 1 - a.val) * (k - 1 - a.val).choose 2) =
      ∑ j ∈ Finset.range k, j * j.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun a => (k - 1 - a) * (k - 1 - a).choose 2) k]
    refine Finset.sum_bij (fun a _ => k - 1 - a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_range] at ha ⊢
      omega
    · intro a1 ha1 a2 ha2 heq
      rw [Finset.mem_range] at ha1 ha2
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  rw [hrev, sum_mul_choose_two]

end OMA.P_mo_237441

/-- Proof of `OMA.S_mo_237441.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_237441.main := by
  intro m d _ key hkey
  constructor
  · rw [SquareSymbols, Nat.card_sigma]
    have hfib : ∀ S : Support m d,
        Nat.card {f : Fin 4 → LocalCircuit d S.1 //
          f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
          2 * (d + 2).choose 2 + 12 * (d + 2).choose 3 + 24 * (d + 2).choose 4 := by
      intro S
      let e := OMA.P_mo_237441.localCircuitEquivFin S
      let eqv : {f : Fin 4 → LocalCircuit d S.1 //
            f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} ≃
          {f : Fin 4 → Fin (d + 2) //
            f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} :=
        { toFun := fun f => ⟨fun i => e (f.1 i),
            e.injective.ne f.2.1, e.injective.ne f.2.2.1,
            e.injective.ne f.2.2.2.1, e.injective.ne f.2.2.2.2⟩
          invFun := fun f => ⟨fun i => e.symm (f.1 i),
            e.symm.injective.ne f.2.1, e.symm.injective.ne f.2.2.1,
            e.symm.injective.ne f.2.2.2.1, e.symm.injective.ne f.2.2.2.2⟩
          left_inv := fun f => by apply Subtype.ext; funext i; exact e.symm_apply_apply _
          right_inv := fun f => by apply Subtype.ext; funext i; exact e.apply_symm_apply _ }
      rw [Nat.card_congr eqv, OMA.P_mo_237441.square_fiber_card]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, OMA.P_mo_237441.card_support]
  · rw [RoundSymbols, Nat.card_sigma]
    have hfib : ∀ S : Support m d,
        Nat.card {f : Fin 4 → LocalCircuit d S.1 //
          key (f 0).val < key (f 1).val ∧ key (f 2).val < key (f 3).val ∧
          key (f 0).val < key (f 2).val} =
          2 * (d + 2).choose 3 + 3 * (d + 2).choose 4 := by
      intro S
      have hcardS : Fintype.card (LocalCircuit d S.1) = d + 2 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr (OMA.P_mo_237441.localCircuitEquivFin S),
          Nat.card_fin]
      have hkey_inj : Function.Injective (fun U : LocalCircuit d S.1 => key U.1) :=
        fun U V h => Subtype.ext (hkey h)
      obtain ⟨o, ho⟩ := OMA.P_mo_237441.orderEquivFin (fun U : LocalCircuit d S.1 => key U.1) hkey_inj
      let e : LocalCircuit d S.1 ≃ Fin (d + 2) := o.trans (Fin.castOrderIso hcardS).toEquiv
      have he : ∀ U V : LocalCircuit d S.1, key U.1 < key V.1 ↔ e U < e V := by
        intro U V
        rw [ho U V]
        rfl
      let eqv : {f : Fin 4 → LocalCircuit d S.1 //
            key (f 0).val < key (f 1).val ∧ key (f 2).val < key (f 3).val ∧
            key (f 0).val < key (f 2).val} ≃
          {f : Fin 4 → Fin (d + 2) // f 0 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 2} :=
        { toFun := fun f => ⟨fun i => e (f.1 i),
            (he _ _).mp f.2.1, (he _ _).mp f.2.2.1, (he _ _).mp f.2.2.2⟩
          invFun := fun f => ⟨fun i => e.symm (f.1 i),
            by rw [he]; simpa using f.2.1,
            by rw [he]; simpa using f.2.2.1,
            by rw [he]; simpa using f.2.2.2⟩
          left_inv := fun f => by apply Subtype.ext; funext i; exact e.symm_apply_apply _
          right_inv := fun f => by apply Subtype.ext; funext i; exact e.apply_symm_apply _ }
      rw [Nat.card_congr eqv, OMA.P_mo_237441.round_fiber_card]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, OMA.P_mo_237441.card_support]
