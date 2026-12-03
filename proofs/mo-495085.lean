import OMAStatements.S_mo_495085

open Filter
open scoped Topology

namespace OMA.X_mo_495085

open OMA.S_mo_495085

theorem energy_nil (c : ℝ) (k : ℕ) : energy c k [] = 0 := rfl

theorem energy_cons (c : ℝ) (k : ℕ) (x : ℝ) (v : List ℝ) :
    energy c k (x :: v) = (k : ℝ) * c * x ^ 2 + 2 * x * v.headD 0 + energy c (k + 1) v := rfl

theorem mass_nil : mass [] = 0 := rfl

theorem mass_cons (x : ℝ) (v : List ℝ) : mass (x :: v) = x ^ 2 + mass v := by
  simp [mass]

theorem mass_append (h t : List ℝ) : mass (h ++ t) = mass h + mass t := by
  simp [mass]

theorem mass_nonneg (v : List ℝ) : 0 ≤ mass v := by
  induction v with
  | nil => simp [mass_nil]
  | cons x v ih => rw [mass_cons]; positivity

theorem headD_sq_le (v : List ℝ) : (v.headD 0) ^ 2 ≤ mass v := by
  cases v with
  | nil => simp [mass_nil]
  | cons x v => simp only [List.headD_cons, mass_cons]; linarith [mass_nonneg v]

/-- Lower bound for `c ≥ 0`. -/
theorem invB {c : ℝ} (hc : 0 ≤ c) : ∀ (v : List ℝ) (k : ℕ),
    ((k : ℝ) * c - 2) * mass v + (v.headD 0) ^ 2 ≤ energy c k v := by
  intro v
  induction v with
  | nil => intro k; simp [energy_nil, mass_nil]
  | cons x v ih =>
    intro k
    have h1 := ih (k + 1)
    have hm := mass_nonneg v
    rw [energy_cons, mass_cons, List.headD_cons]
    push_cast at h1
    nlinarith [sq_nonneg (x + v.headD 0), mul_nonneg hc hm]

/-- Lower bound for any `c`. -/
theorem invA (c : ℝ) : ∀ (v : List ℝ) (k : ℕ),
    (-(|c| * ((k : ℝ) + v.length)) - 2) * mass v + (v.headD 0) ^ 2 ≤ energy c k v := by
  intro v
  induction v with
  | nil => intro k; simp [energy_nil, mass_nil]
  | cons x v ih =>
    intro k
    have h1 := ih (k + 1)
    have hm := mass_nonneg v
    rw [energy_cons, mass_cons, List.headD_cons, List.length_cons]
    push_cast at h1 ⊢
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hl : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
    have h2 : -(|c| * ((k : ℝ) + (v.length + 1))) ≤ (k : ℝ) * c := by
      have := neg_abs_le c
      nlinarith [abs_nonneg c]
    nlinarith [sq_nonneg (x + v.headD 0), sq_nonneg x, mul_nonneg (abs_nonneg c) hm]

theorem energy_pad (c : ℝ) : ∀ (v : List ℝ) (k : ℕ), energy c k (v ++ [0]) = energy c k v := by
  intro v
  induction v with
  | nil => intro k; simp [energy_cons, energy_nil]
  | cons x v ih =>
    intro k
    rw [List.cons_append, energy_cons, energy_cons, ih]
    congr 2
    cases v <;> simp

theorem energy_zero_mass (c : ℝ) : ∀ (v : List ℝ) (k : ℕ), mass v = 0 → energy c k v = 0 := by
  intro v
  induction v with
  | nil => intro k _; rfl
  | cons x v ih =>
    intro k h
    rw [mass_cons] at h
    have hm := mass_nonneg v
    have hx : x = 0 := by nlinarith [sq_nonneg x]
    have hv : mass v = 0 := by nlinarith [sq_nonneg x]
    rw [energy_cons, hx, ih (k + 1) hv]
    ring

theorem energy_split (c : ℝ) (y : ℝ) (t : List ℝ) : ∀ (h0 : List ℝ) (k : ℕ),
    energy c k (h0 ++ [y] ++ t) = energy c k (h0 ++ [y]) + 2 * y * t.headD 0
      + energy c (k + h0.length + 1) t := by
  intro h0
  induction h0 with
  | nil => intro k; simp [energy_cons, energy_nil]
  | cons x h0 ih =>
    intro k
    simp only [List.cons_append, energy_cons]
    have e : (h0 ++ [y] ++ t).headD 0 = (h0 ++ [y]).headD 0 := by cases h0 <;> simp
    rw [e, ih (k + 1), List.length_cons,
      show k + (h0.length + 1) + 1 = k + 1 + h0.length + 1 by omega]
    ring

theorem energy_unit (c : ℝ) : ∀ (n k : ℕ), energy c k (List.replicate n 0 ++ [1]) = ((k : ℝ) + n) * c := by
  intro n
  induction n with
  | zero => intro k; simp [energy_cons, energy_nil]
  | succ n ih =>
    intro k
    rw [List.replicate_succ, List.cons_append, energy_cons, ih (k + 1)]
    push_cast; ring

theorem mass_unit (n : ℕ) : mass (List.replicate n 0 ++ [1]) = 1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [List.replicate_succ, List.cons_append, mass_cons, ih]; ring

def alt : ℕ → ℝ → List ℝ
  | 0, s => [s]
  | n + 1, s => s :: alt n (-s)

theorem alt_props : ∀ (n : ℕ) (s : ℝ) (k : ℕ), (alt n s).length = n + 1 ∧
    mass (alt n s) = ((n : ℝ) + 1) * s ^ 2 ∧ energy 0 k (alt n s) = -2 * n * s ^ 2 ∧
    (alt n s).headD 0 = s := by
  intro n
  induction n with
  | zero => intro s k; simp [alt, mass, energy_cons, energy_nil]
  | succ n ih =>
    intro s k
    obtain ⟨h1, h2, h3, h4⟩ := ih (-s) (k + 1)
    refine ⟨by simp [alt, h1], ?_, ?_, rfl⟩
    · simp only [alt, mass_cons, h2]; push_cast; ring
    · simp only [alt, energy_cons, h3, h4]; push_cast; ring

theorem bdd_R (c : ℝ) (n : ℕ) : BddBelow (RayleighValues c n) := by
  refine ⟨-(|c| * ((n : ℝ) + 1)) - 2, ?_⟩
  rintro q ⟨v, hv, hm, rfl⟩
  rw [le_div_iff₀ hm]
  have := invA c v 0
  rw [hv] at this
  push_cast at this
  nlinarith [sq_nonneg (v.headD 0)]

theorem nonempty_R (c : ℝ) (n : ℕ) : (RayleighValues c n).Nonempty :=
  ⟨_, List.replicate n 0 ++ [1], by simp, by rw [mass_unit]; norm_num, rfl⟩

theorem S_le (c : ℝ) (n : ℕ) (v : List ℝ) (hv : v.length = n + 1) (hm : 0 < mass v) :
    smallest c n ≤ energy c 0 v / mass v :=
  csInf_le (bdd_R c n) ⟨v, hv, hm, rfl⟩

theorem le_S (c : ℝ) (n : ℕ) (b : ℝ)
    (h : ∀ v : List ℝ, v.length = n + 1 → 0 < mass v → b ≤ energy c 0 v / mass v) :
    b ≤ smallest c n :=
  le_csInf (nonempty_R c n) (by rintro q ⟨v, hv, hm, rfl⟩; exact h v hv hm)

theorem S_mul_le (c : ℝ) (n : ℕ) (v : List ℝ) (hv : v.length = n + 1) :
    smallest c n * mass v ≤ energy c 0 v := by
  rcases eq_or_lt_of_le (mass_nonneg v) with h | h
  · rw [← h, energy_zero_mass c v 0 h.symm, mul_zero]
  · have := S_le c n v hv h
    rwa [le_div_iff₀ h] at this

theorem S_nonpos (c : ℝ) (n : ℕ) : smallest c n ≤ 0 := by
  have hv : (1 :: List.replicate n (0 : ℝ)).length = n + 1 := by simp
  have hm : mass (1 :: List.replicate n (0 : ℝ)) = 1 := by
    rw [mass_cons]; simp [mass]
  have hz : mass (List.replicate n (0 : ℝ)) = 0 := by simp [mass]
  have he : energy c 0 (1 :: List.replicate n (0 : ℝ)) = 0 := by
    rw [energy_cons, energy_zero_mass c _ 1 hz]
    cases n <;> simp [List.replicate_succ]
  have := S_le c n _ hv (by rw [hm]; norm_num)
  rwa [he, hm, zero_div] at this

theorem S_anti (c : ℝ) : Antitone (smallest c) := by
  apply antitone_nat_of_succ_le
  intro n
  apply le_S
  intro v hv hm
  have hv' : (v ++ [0]).length = n + 1 + 1 := by simp [hv]
  have hm' : mass (v ++ [0]) = mass v := by rw [mass_append]; simp [mass]
  have := S_le c (n + 1) (v ++ [0]) hv' (by rw [hm']; exact hm)
  rwa [energy_pad, hm'] at this

theorem S_ge_neg_two {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : -2 ≤ smallest c n := by
  apply le_S
  intro v _ hm
  rw [le_div_iff₀ hm]
  have := invB hc v 0
  push_cast at this
  nlinarith [sq_nonneg (v.headD 0)]

theorem key_lower {c : ℝ} (hc : 0 < c) (n : ℕ) (hD : 2 < ((n : ℝ) + 1) * c) (m : ℕ) (hnm : n < m) :
    smallest c n - (((n : ℝ) + 1) * c - 2)⁻¹ ≤ smallest c m := by
  set D := ((n : ℝ) + 1) * c - 2 with hDdef
  have hD0 : 0 < D := by linarith
  set δ := D⁻¹
  have hδ : δ * D = 1 := inv_mul_cancel₀ hD0.ne'
  have hδ0 : 0 < δ := inv_pos.2 hD0
  set lam := smallest c n
  have hlam : lam ≤ 0 := S_nonpos c n
  apply le_S
  intro v hv hm
  rw [le_div_iff₀ hm]
  have hlen : (v.take (n + 1)).length = n + 1 := by rw [List.length_take]; omega
  rcases List.eq_nil_or_concat (v.take (n + 1)) with hH | ⟨h0, y, hH⟩
  · rw [hH] at hlen; simp at hlen
  rw [List.concat_eq_append] at hH
  set T := v.drop (n + 1)
  have hvsplit : v = h0 ++ [y] ++ T := by rw [← hH, List.take_append_drop]
  have hh0 : h0.length = n := by rw [hH] at hlen; simp at hlen; omega
  have hE : energy c 0 v = energy c 0 (h0 ++ [y]) + 2 * y * T.headD 0 + energy c (n + 1) T := by
    rw [hvsplit, energy_split, hh0, Nat.zero_add]
  have hEH : lam * mass (h0 ++ [y]) ≤ energy c 0 (h0 ++ [y]) :=
    S_mul_le c n _ (by rw [← hH]; exact hlen)
  have hET := invB hc.le T (n + 1)
  push_cast at hET
  have hy2 : y ^ 2 ≤ mass (h0 ++ [y]) := by
    rw [mass_append]; simp [mass]; exact List.sum_nonneg (by simp; intro a _; positivity)
  have ht2 := headD_sq_le T
  have hmT := mass_nonneg T
  have hmH := mass_nonneg (h0 ++ [y])
  have hmv : mass v = mass (h0 ++ [y]) + mass T := by rw [hvsplit, mass_append]
  have hcross : -(δ * y ^ 2) - D * (T.headD 0) ^ 2 ≤ 2 * y * T.headD 0 := by
    have h1 : 0 ≤ D * (δ * y + T.headD 0) ^ 2 := mul_nonneg hD0.le (sq_nonneg _)
    have h2 : D * (δ * y + T.headD 0) ^ 2
        = (δ * D) * δ * y ^ 2 + 2 * (δ * D) * y * T.headD 0 + D * (T.headD 0) ^ 2 := by ring
    rw [h2, hδ] at h1
    linarith
  rw [hE, hmv]
  have hDT : D * mass T ≤ energy c (n + 1) T - (T.headD 0) ^ 2 := by
    have : D = ((n : ℝ) + 1) * c - 2 := rfl
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hy2 hδ0.le, mul_le_mul_of_nonneg_left ht2 hD0.le]

theorem X_main :
    (∀ c : ℝ, c < 0 → Tendsto (smallest c) atTop atBot) ∧
    Tendsto (smallest 0) atTop (𝓝 (-2)) ∧
    (∀ c : ℝ, 0 < c → ∃ L : ℝ, Tendsto (smallest c) atTop (𝓝 L) ∧
      ∀ n : ℕ, 2 < (n + 1 : ℝ) * c →
        smallest c n - ((n + 1 : ℝ) * c - 2)⁻¹ ≤ L ∧ L ≤ smallest c n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hup : ∀ n, smallest c n ≤ (n : ℝ) * c := by
      intro n
      have := S_le c n (List.replicate n 0 ++ [1]) (by simp) (by rw [mass_unit]; norm_num)
      rwa [energy_unit, mass_unit, div_one, Nat.cast_zero, zero_add] at this
    exact tendsto_atBot_mono hup (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hc)
  · have hlow : ∀ n, -2 ≤ smallest 0 n := S_ge_neg_two le_rfl
    have hup : ∀ n, smallest 0 n ≤ -2 + 2 * (1 / ((n : ℝ) + 1)) := by
      intro n
      obtain ⟨h1, h2, h3, -⟩ := alt_props n 1 0
      have := S_le 0 n (alt n 1) h1 (by rw [h2]; positivity)
      rw [h3, h2] at this
      have e : -2 * (n : ℝ) * 1 ^ 2 / (((n : ℝ) + 1) * 1 ^ 2) = -2 + 2 * (1 / ((n : ℝ) + 1)) := by
        field_simp; ring
      rwa [e] at this
    have hlim : Tendsto (fun n : ℕ => -2 + 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (-2)) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_add (-2)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup
  · intro c hc
    have bdd : BddBelow (Set.range (smallest c)) :=
      ⟨-2, by rintro _ ⟨n, rfl⟩; exact S_ge_neg_two hc.le n⟩
    refine ⟨⨅ n, smallest c n, tendsto_atTop_ciInf (S_anti c) bdd, fun n hn => ⟨?_, ciInf_le bdd n⟩⟩
    apply le_ciInf
    intro m
    rcases lt_or_ge n m with h | h
    · exact key_lower hc n hn m h
    · have h1 := S_anti c h
      have h2 : 0 < ((n + 1 : ℝ) * c - 2)⁻¹ := inv_pos.2 (by linarith)
      linarith

end OMA.X_mo_495085

theorem OMA.solution : type_of% @OMA.S_mo_495085.main := OMA.X_mo_495085.X_main
