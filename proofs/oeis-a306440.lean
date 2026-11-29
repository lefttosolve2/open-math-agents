import OMAStatements.S_oeis_a306440

open OMA.S_oeis_a306440

theorem OMA.solution : type_of% @OMA.S_oeis_a306440.main := by
  intro hD B
  let p : Fin B → ℕ := fun i => Nat.nth Nat.Prime i.val
  have hp_prime : ∀ i, (p i).Prime := fun i =>
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i.val
  have hp_inj : Function.Injective p := by
    intro i j hij
    exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOf_prime).injective hij)
  have hp_sub_pos : ∀ i, 0 < p i - 1 := fun i => by
    have := (hp_prime i).two_le
    omega
  let P : ℕ := ∏ i : Fin B, (p i - 1)
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => hp_sub_pos i
  let M : ℕ := 2 * P
  have hdvd : ∀ i, (p i - 1) ∣ M := fun i =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => p j - 1) (Finset.mem_univ i)) 2
  let c : Fin B → ℕ := fun i => M / (p i - 1)
  have hc_mul : ∀ i, (p i - 1) * c i = M := fun i => Nat.mul_div_cancel' (hdvd i)
  have hc_pos : ∀ i, 0 < c i := by
    intro i
    by_contra h
    have h0 : c i = 0 := by omega
    have hM0 : M = 0 := by rw [← hc_mul i, h0, mul_zero]
    omega
  have hinf : Set.Infinite {x : ℕ | ∀ i : Fin B, (c i * x + 1).Prime} := by
    apply hD B c (fun _ => 1) hc_pos
    intro q hq
    refine ⟨0, ?_⟩
    simp [hq.not_dvd_one]
  let m : ℕ := Finset.univ.sup p
  obtain ⟨x, hxS, hxm⟩ : ({x : ℕ | ∀ i : Fin B, (c i * x + 1).Prime} \ {x : ℕ | x ≤ m}).Nonempty :=
    (hinf.diff (Set.finite_le_nat m)).nonempty
  have hx_gt : m < x := by
    simp only [Set.mem_setOf_eq] at hxm
    omega
  refine ⟨P * x, ?_⟩
  let f : Fin B → ℕ × ℕ := fun i => (p i, c i * x + 1)
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact hp_inj (congrArg Prod.fst hij)
  have hsub : Finset.univ.image f ⊆
      (Finset.range (2 * (P * x) + 2) ×ˢ Finset.range (2 * (P * x) + 2)).filter (fun pq : ℕ × ℕ =>
        pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧ (pq.1 - 1) * (pq.2 - 1) = 2 * (P * x)) := by
    intro pq hpq
    rcases Finset.mem_image.mp hpq with ⟨i, _, rfl⟩
    have hpi_le : p i ≤ m := Finset.le_sup (f := p) (Finset.mem_univ i)
    have hlt : p i < c i * x + 1 := by
      have h1 : 1 ≤ c i := hc_pos i
      have h2 : x ≤ c i * x := Nat.le_mul_of_pos_left x h1
      omega
    have heq : (p i - 1) * (c i * x + 1 - 1) = 2 * (P * x) := by
      have h1 : c i * x + 1 - 1 = c i * x := Nat.add_sub_cancel _ 1
      rw [h1, ← mul_assoc, hc_mul i]
      dsimp only [M]
      ring
    have hcx_le : c i * x ≤ 2 * (P * x) := by
      have h1 : 1 ≤ p i - 1 := hp_sub_pos i
      have h2 : c i * x ≤ (p i - 1) * (c i * x) := Nat.le_mul_of_pos_left _ h1
      have h3 : (p i - 1) * (c i * x) = 2 * (P * x) := by
        rw [← mul_assoc, hc_mul i]; dsimp only [M]; ring
      omega
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp only [f]
    exact ⟨⟨by omega, by omega⟩, hp_prime i, hxS i, hlt, heq⟩
  calc B = (Finset.univ : Finset (Fin B)).card := (Fintype.card_fin B).symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ a (P * x) := Finset.card_le_card hsub
