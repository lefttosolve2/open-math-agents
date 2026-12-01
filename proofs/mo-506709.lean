import OMAStatements.S_mo_506709

open OMA.S_mo_506709

private def point {p q : ℕ} (k : ZMod q) (a : ZMod p) (b c t : ZMod q) :
    RajahElem p q :=
  (a, b, c, t + k * b * c)

theorem OMA.solution : type_of% @OMA.S_mo_506709.main := by
  intro p q μ φ hp hq _ hq2 _ hmp hm hφ
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let m : ZMod q := μ
  let k : ZMod q := (φ : ZMod q) / 2
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have hf : (φ : ZMod q) = 2 * k := by
    change (φ : ZMod q) = 2 * ((φ : ZMod q) / 2)
    rw [mul_comm, div_mul_cancel₀ _ htwo]
  have hord : orderOf m = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hmp) with h | h
    · exact (hm (orderOf_eq_one_iff.mp h)).elim
    · exact h
  let u (i : ZMod p) : ZMod q := m ^ i.val
  let v (i : ZMod p) : ZMod q := u i ^ (p - 1)
  have hu_zero : u 0 = 1 := by simp [u]
  have hv_zero : v 0 = 1 := by simp [v, hu_zero]
  have hu_add (i j : ZMod p) : u (i + j) = u i * u j := by
    have hmod (n : ℕ) : m ^ (n % p) = m ^ n := by rw [← hord, pow_mod_orderOf]
    change m ^ (i + j).val = m ^ i.val * m ^ j.val
    rw [ZMod.val_add, hmod, pow_add]
  have hv_add (i j : ZMod p) : v (i + j) = v i * v j := by
    change u (i + j) ^ (p - 1) = u i ^ (p - 1) * u j ^ (p - 1)
    rw [hu_add, mul_pow]
  have hu_pow (i : ZMod p) : u i ^ p = 1 := by
    change (m ^ i.val) ^ p = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hmp, one_pow]
  have huv (i : ZMod p) : u i * v i = 1 := by
    change u i * u i ^ (p - 1) = 1
    rw [← pow_succ', show p - 1 + 1 = p by have := hp.two_le; omega, hu_pow]
  have hv_exp (i : ZMod p) : m ^ ((p - 1) * i.val) = v i := by
    change m ^ ((p - 1) * i.val) = (m ^ i.val) ^ (p - 1)
    rw [Nat.mul_comm, pow_mul]
  have hw_exp (i : ZMod p) : m ^ ((p - 2) * i.val) = v i ^ 2 := by
    change m ^ ((p - 2) * i.val) = (u i ^ (p - 1)) ^ 2
    rw [← pow_mul, show (p - 1) * 2 = (p - 2) + p by have := hp.two_le; omega,
      pow_add, hu_pow, mul_one]
    change m ^ ((p - 2) * i.val) = (m ^ i.val) ^ (p - 2)
    rw [Nat.mul_comm, pow_mul]
  have hu_ne_one (i : ZMod p) (hi : i ≠ 0) : u i ≠ 1 := by
    intro h
    change m ^ i.val = 1 at h
    have hdvd := orderOf_dvd_of_pow_eq_one h
    rw [hord] at hdvd
    exact hi ((ZMod.val_eq_zero i).mp (Nat.eq_zero_of_dvd_of_lt hdvd i.val_lt))
  have hv_ne_one (i : ZMod p) (hi : i ≠ 0) : v i ≠ 1 := by
    intro h
    exact hu_ne_one i hi (by simpa only [h, mul_one] using huv i)
  have hcorrection (i : ZMod p) :
      (u i - v i ^ 2) * (m - 1)⁻¹ = k * (v i ^ 2 - u i) := by
    rcases hφ with hp3 | hφ
    · have h3 : u i ^ 3 = 1 := by rw [← hp3, hu_pow]
      have hv2 : v i ^ 2 = u i := by
        change (u i ^ (p - 1)) ^ 2 = u i
        rw [show p - 1 = 2 by omega]
        calc
          (u i ^ 2) ^ 2 = u i ^ 3 * u i := by ring
          _ = u i := by rw [h3, one_mul]
      rw [hv2, sub_self, zero_mul, mul_zero]
    · have hm1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm
      have hk : k = -(m - 1)⁻¹ := by
        apply mul_right_cancel₀ hm1
        rw [neg_mul, inv_mul_cancel₀ hm1]
        apply mul_left_cancel₀ htwo
        rw [← mul_assoc, ← hf]
        simpa using hφ
      rw [hk]
      ring
  -- The shifted last coordinate is linear on products with proportional middle coordinates.
  have mulPoint (i j : ZMod p) {b₁ c₁ t₁ b₂ c₂ t₂ : ZMod q}
      (hbc : b₁ * c₂ = b₂ * c₁) :
      rajahMul p q μ φ (point k i b₁ c₁ t₁) (point k j b₂ c₂ t₂) =
        point k (i + j) (b₁ * v j + b₂) (c₁ * v j + c₂) (t₁ * u j + t₂) := by
    change (i + j, b₁ * m ^ ((p - 1) * j.val) + b₂, c₁ * m ^ ((p - 1) * j.val) + c₂,
      (t₁ + k * b₁ * c₁) * u j + (t₂ + k * b₂ * c₂)
        + (φ : ZMod q) * b₂ * c₁ * m ^ ((p - 1) * j.val)
        + (b₁ * c₁ * (u j - m ^ ((p - 2) * j.val))
          + (b₁ * c₂ - b₂ * c₁) * (m ^ (i.val + j.val) - m ^ ((p - 1) * j.val)))
          * (m - 1)⁻¹) = _
    rw [hv_exp, hw_exp, sub_eq_zero.mpr hbc, zero_mul, add_zero, hf]
    apply congrArg (fun t : ZMod q => (i + j, b₁ * v j + b₂, c₁ * v j + c₂, t))
    calc
      _ = (t₁ + k * b₁ * c₁) * u j + (t₂ + k * b₂ * c₂) + (2 * k) * b₂ * c₁ * v j
          + b₁ * c₁ * ((u j - v j ^ 2) * (m - 1)⁻¹) := by ring
      _ = _ := by
        rw [hcorrection]
        linear_combination -(k * v j) * hbc
  -- The multiplicative weights give additive sections of the first coordinate.
  let graph (B C T : ZMod q) (i : ZMod p) : RajahElem p q :=
    point k i (B * (1 - v i)) (C * (1 - v i)) (T * (1 - u i))
  have graph_inj (B C T : ZMod q) : Function.Injective (graph B C T) :=
    fun _ _ h => congrArg Prod.fst h
  have graph_zero (B C T : ZMod q) : graph B C T 0 = rajahOne p q := by
    simp [graph, point, rajahOne, hu_zero, hv_zero]
  have graph_mul (B C T : ZMod q) (i j : ZMod p) :
      rajahMul p q μ φ (graph B C T i) (graph B C T j) = graph B C T (i + j) := by
    dsimp only [graph]
    rw [mulPoint i j (by ring), hv_add, hu_add]
    congr 1 <;> ring
  rintro ⟨a, b, c, d⟩
  by_cases ha : a = 0
  · subst a
    by_cases hzero : b = 0 ∧ c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hzero
      exact ⟨p, hp, graph 0 0 0, graph_inj 0 0 0, graph_zero 0 0 0,
        graph_mul 0 0 0, 0, graph_zero 0 0 0⟩
    -- At first coordinate zero, each line in the shifted coordinates is additive.
    · let t := d - k * b * c
      let emb (i : ZMod q) : RajahElem p q := point k 0 (i * b) (i * c) (i * t)
      refine ⟨q, hq, emb, ?_, ?_, ?_, 1, ?_⟩
      · intro i j h
        by_cases hb : b = 0
        · by_cases hc : c = 0
          · have hd : d ≠ 0 := fun hd => hzero ⟨hb, hc, hd⟩
            apply mul_right_cancel₀ hd
            simpa [emb, point, t, hb, hc] using
              congrArg (fun x : RajahElem p q => x.2.2.2) h
          · exact mul_right_cancel₀ hc (congrArg (fun x : RajahElem p q => x.2.2.1) h)
        · exact mul_right_cancel₀ hb (congrArg (fun x : RajahElem p q => x.2.1) h)
      · simp [emb, point, rajahOne]
      · intro i j
        dsimp only [emb]
        rw [mulPoint 0 0 (by ring), hu_zero, hv_zero, zero_add]
        congr 1 <;> ring
      · simp [emb, point, t]
  · let B := b / (1 - v a)
    let C := c / (1 - v a)
    let T := (d - k * b * c) / (1 - u a)
    have hv₀ : 1 - v a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hv_ne_one a ha))
    have hu₀ : 1 - u a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hu_ne_one a ha))
    refine ⟨p, hp, graph B C T, graph_inj B C T, graph_zero B C T, graph_mul B C T, a, ?_⟩
    simp [graph, point, B, C, T, div_mul_cancel₀ _ hv₀, div_mul_cancel₀ _ hu₀]
