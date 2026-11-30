import OMAStatements.S_mo_340006

open OMA.S_mo_340006

private lemma pairCriterion (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (v : ZMod p) :
    (pairSum A v).card = A.card ^ 2 ↔
      ∀ x ∈ differences A, ∀ y ∈ differences A, v * x + y = 0 → x = 0 ∧ y = 0 := by
  rw [pairSum, pow_two, ← Finset.card_product, Finset.card_image_iff]
  constructor
  · intro h x hx y hy he
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    have hh : (a, c) = (b, d) :=
      h (Finset.mem_product.mpr ⟨ha, hc⟩) (Finset.mem_product.mpr ⟨hb, hd⟩) (by
        change v * a + c = v * b + d
        linear_combination he)
    exact ⟨sub_eq_zero.mpr (congrArg Prod.fst hh), sub_eq_zero.mpr (congrArg Prod.snd hh)⟩
  · intro h a ha b hb he
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
    change v * a.1 + a.2 = v * b.1 + b.2 at he
    obtain ⟨h₁, h₂⟩ := h _ ⟨_, ha₁, _, hb₁, rfl⟩ _ ⟨_, ha₂, _, hb₂, rfl⟩
      (by linear_combination he)
    exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)

private lemma tripleCriterion (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (v : ZMod p) :
    (tripleSum A v).card = A.card ^ 3 ↔
      ∀ x ∈ differences A, ∀ y ∈ differences A, ∀ z ∈ differences A,
        v ^ 2 * x + v * y + z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  have hcard : (A ×ˢ (A ×ˢ A)).card = A.card ^ 3 := by
    simp only [Finset.card_product]
    ring
  rw [tripleSum, ← hcard, Finset.card_image_iff]
  constructor
  · intro h x hx y hy z hz he
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    obtain ⟨e, he', f, hf, rfl⟩ := hz
    have hh : (a, c, e) = (b, d, f) :=
      h (by simp [ha, hc, he']) (by simp [hb, hd, hf]) (by
        change v ^ 2 * a + v * c + e = v ^ 2 * b + v * d + f
        linear_combination he)
    exact ⟨sub_eq_zero.mpr (congrArg Prod.fst hh),
      sub_eq_zero.mpr (congrArg (fun q => q.2.1) hh),
      sub_eq_zero.mpr (congrArg (fun q => q.2.2) hh)⟩
  · intro h a ha b hb he
    obtain ⟨ha₁, ha'⟩ := Finset.mem_product.mp ha
    obtain ⟨ha₂, ha₃⟩ := Finset.mem_product.mp ha'
    obtain ⟨hb₁, hb'⟩ := Finset.mem_product.mp hb
    obtain ⟨hb₂, hb₃⟩ := Finset.mem_product.mp hb'
    change v ^ 2 * a.1 + v * a.2.1 + a.2.2 = v ^ 2 * b.1 + v * b.2.1 + b.2.2 at he
    obtain ⟨h₁, h₂, h₃⟩ := h _ ⟨_, ha₁, _, hb₁, rfl⟩ _ ⟨_, ha₂, _, hb₂, rfl⟩
      _ ⟨_, ha₃, _, hb₃, rfl⟩ (by linear_combination he)
    exact Prod.ext (sub_eq_zero.mp h₁) (Prod.ext (sub_eq_zero.mp h₂) (sub_eq_zero.mp h₃))

theorem OMA.solution : type_of% @OMA.S_mo_340006.main := by
  refine ⟨fun p _ A v _ => ⟨pairCriterion p A v, tripleCriterion p A v⟩, ?_, ?_⟩
  · refine ⟨19, 2, ⟨by decide⟩, 7, by decide, ?_, by decide⟩
    exact orderOf_eq_prime (by decide) (by decide)
  · intro p k _ v hk _ ho
    have h0 : (0 : ZMod p) ∈ initialSegment p k := by
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by positivity), by simp⟩
    have hk' : 1 < 2 ^ k := one_lt_pow₀ (by decide) (Nat.ne_of_gt hk)
    have h1 : (1 : ZMod p) ∈ initialSegment p k := by
      exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hk', by simp⟩
    have hd : (1 : ZMod p) ∈ differences (initialSegment p k) :=
      ⟨1, h1, 0, h0, sub_zero _⟩
    have hv := (orderOf_eq_prime_iff (p := 3)).mp ho
    have hc : v ^ 2 + v + 1 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hv.2)
      calc
        (v - 1) * (v ^ 2 + v + 1) = v ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hv.1
    have hn : (tripleSum (initialSegment p k) v).card ≠ (initialSegment p k).card ^ 3 := by
      intro he
      have h := (tripleCriterion p _ _).mp he 1 hd 1 hd 1 hd (by simpa using hc)
      exact one_ne_zero h.1
    have hle : (tripleSum (initialSegment p k) v).card ≤ (initialSegment p k).card ^ 3 := by
      unfold tripleSum
      apply Finset.card_image_le.trans
      simp only [Finset.card_product]
      exact le_of_eq (by ring)
    have hseg : (initialSegment p k).card ≤ 2 ^ k := by
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    exact (lt_of_le_of_ne hle hn).trans_le (Nat.pow_le_pow_left hseg 3)
