import OMAStatements.S_oeis_a084617

/-!
The square lattice supplies the lower bound for sides one through seven.
Above that range, exact integer coordinates on a scaled grid suffice for
lower bounds. For upper bounds, flooring the scaled coordinates of any real
packing loses at most two grid units of separation and preserves its size.
-/

namespace OMA.R_oeis_a084617_R1

open OMA.S_oeis_a084617

private noncomputable def gridPoint (m : ℤ) (p : ℝ × ℝ) : ℤ × ℤ :=
  (⌊(m : ℝ) * (p.1 - 1 / 2)⌋, ⌊(m : ℝ) * (p.2 - 1 / 2)⌋)

private theorem floor_bound {m : ℤ} (hm : 0 ≤ m) {n : ℕ} {x : ℝ}
    (lo : 1 / 2 ≤ x) (hi : x ≤ (n : ℝ) - 1 / 2) :
    0 ≤ ⌊(m : ℝ) * (x - 1 / 2)⌋ ∧ ⌊(m : ℝ) * (x - 1 / 2)⌋ ≤ m * (n - 1) := by
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨Int.le_floor.mpr (by push_cast; positivity), ?_⟩
  apply Int.floor_le_iff.mpr
  push_cast
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hi (1 / 2)) hm'
  linarith

private theorem floor_error (m : ℤ) (x y : ℝ) :
    |(m : ℝ) * (x - y)| ≤
      |(⌊(m : ℝ) * (x - 1 / 2)⌋ : ℝ) - (⌊(m : ℝ) * (y - 1 / 2)⌋ : ℝ)| + 1 := by
  let u : ℝ := (m : ℝ) * (x - 1 / 2)
  let v : ℝ := (m : ℝ) * (y - 1 / 2)
  have he : (m : ℝ) * (x - y) = u - v := by dsimp [u, v]; ring
  rw [he]
  change |u - v| ≤ |(⌊u⌋ : ℝ) - (⌊v⌋ : ℝ)| + 1
  rw [abs_le]
  constructor
  · linarith only [Int.floor_le u, Int.lt_floor_add_one v,
      neg_abs_le ((⌊u⌋ : ℝ) - (⌊v⌋ : ℝ))]
  · linarith only [Int.lt_floor_add_one u, Int.floor_le v,
      le_abs_self ((⌊u⌋ : ℝ) - (⌊v⌋ : ℝ))]

private theorem rounded_separation {m : ℤ} (hm : 3 ≤ m) {p q : ℝ × ℝ}
    (hpq : 1 ≤ (p.1 - q.1)^2 + (p.2 - q.2)^2) :
    (m - 2)^2 ≤ ((gridPoint m p).1 - (gridPoint m q).1)^2 +
      ((gridPoint m p).2 - (gridPoint m q).2)^2 := by
  let a : ℝ := |((gridPoint m p).1 : ℝ) - (gridPoint m q).1|
  let b : ℝ := |((gridPoint m p).2 : ℝ) - (gridPoint m q).2|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hx : |(m : ℝ) * (p.1 - q.1)| ≤ a + 1 := floor_error m p.1 q.1
  have hy : |(m : ℝ) * (p.2 - q.2)| ≤ b + 1 := floor_error m p.2 q.2
  have hx2 := (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ a + 1)).mpr hx
  have hy2 := (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ b + 1)).mpr hy
  rw [sq_abs] at hx2 hy2
  have hscaled : (m : ℝ)^2 ≤ ((m : ℝ) * (p.1 - q.1))^2 + ((m : ℝ) * (p.2 - q.2))^2 := by
    rw [mul_pow, mul_pow, ← mul_add]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpq (sq_nonneg (m : ℝ))
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  by_contra! h
  have hab : a^2 + b^2 < ((m : ℝ) - 2)^2 := by
    dsimp only [a, b]
    simp only [sq_abs]
    exact_mod_cast h
  have hgap : 0 ≤ (m : ℝ) - 2 := by linarith
  have ham := (sq_le_sq₀ ha hgap).mp (by nlinarith only [hab, sq_nonneg b])
  have hbm := (sq_le_sq₀ hb hgap).mp (by nlinarith only [hab, sq_nonneg a])
  nlinarith only [hscaled, hx2, hy2, hab, ham, hbm]

private theorem rounding {n : ℕ} {m : ℤ} (hm : 3 ≤ m) {S : Finset (ℝ × ℝ)}
    (hS : IsPacking n S) :
    ∃ T : Finset (ℤ × ℤ), T.card = S.card ∧
      (∀ p ∈ T, 0 ≤ p.1 ∧ p.1 ≤ m * (n - 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ m * (n - 1)) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → (m - 2)^2 ≤ (p.1 - q.1)^2 + (p.2 - q.2)^2) := by
  refine ⟨S.image (gridPoint m), Finset.card_image_of_injOn ?_, ?_, ?_⟩
  · intro p hp q hq he
    by_contra hpq
    have h := rounded_separation hm (hS.2 p hp q hq hpq)
    simp [he] at h
    have hm' : (1 : ℤ) ≤ m - 2 := by omega
    nlinarith
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx, hx', hy, hy'⟩ := hS.1 u hu
    obtain ⟨h₁, h₂⟩ := floor_bound (by omega : 0 ≤ m) hx hx'
    obtain ⟨h₃, h₄⟩ := floor_bound (by omega : 0 ≤ m) hy hy'
    exact ⟨h₁, h₂, h₃, h₄⟩
  · intro p hp q hq hpq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact rounded_separation hm (hS.2 u hu v hv (fun h => hpq (congrArg _ h)))

private noncomputable def realPoint (m : ℤ) (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ) / m + 1 / 2, (p.2 : ℝ) / m + 1 / 2)

private theorem realPoint_injective {m : ℤ} (hm : 0 < m) : Function.Injective (realPoint m) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  intro p q he
  apply Prod.ext
  · have h := congrArg Prod.fst he
    change (p.1 : ℝ) / m + 1 / 2 = (q.1 : ℝ) / m + 1 / 2 at h
    have h' : (p.1 : ℝ) = q.1 := (div_left_inj' hm').mp (add_right_cancel h)
    exact_mod_cast h'
  · have h := congrArg Prod.snd he
    change (p.2 : ℝ) / m + 1 / 2 = (q.2 : ℝ) / m + 1 / 2 at h
    have h' : (p.2 : ℝ) = q.2 := (div_left_inj' hm').mp (add_right_cancel h)
    exact_mod_cast h'

private theorem from_grid {n : ℕ} {m : ℤ} (hm : 0 < m) (T : Finset (ℤ × ℤ))
    (hbox : ∀ p ∈ T, 0 ≤ p.1 ∧ p.1 ≤ m * (n - 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ m * (n - 1))
    (hsep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → m^2 ≤ (p.1 - q.1)^2 + (p.2 - q.2)^2) :
    ∃ S : Finset (ℝ × ℝ), S.card = T.card ∧ IsPacking n S := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨T.image (realPoint m), Finset.card_image_of_injective _ (realPoint_injective hm), ?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hbox u hu
    have hx : (u.1 : ℝ) / m ≤ (n : ℝ) - 1 := by
      apply (div_le_iff₀ hm').mpr
      rw [mul_comm]
      exact_mod_cast h₂
    have hy : (u.2 : ℝ) / m ≤ (n : ℝ) - 1 := by
      apply (div_le_iff₀ hm').mpr
      rw [mul_comm]
      exact_mod_cast h₄
    have hx' : 0 ≤ (u.1 : ℝ) / m := div_nonneg (by exact_mod_cast h₁) hm'.le
    have hy' : 0 ≤ (u.2 : ℝ) / m := div_nonneg (by exact_mod_cast h₃) hm'.le
    dsimp [realPoint]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro p hp q hq hpq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    have h : (m : ℝ)^2 ≤ ((u.1 : ℝ) - v.1)^2 + ((u.2 : ℝ) - v.2)^2 := by
      exact_mod_cast hsep u hu v hv (fun he => hpq (congrArg _ he))
    simp only [realPoint, add_sub_add_right_eq_sub, ← sub_div, div_pow, ← add_div]
    exact (one_le_div (by positivity)).mpr h

private theorem int_sq_sub {u v : ℤ} (hne : u ≠ v) : 1 ≤ (u - v)^2 := by
  have h : 1 ≤ |u - v| := by
    rw [abs_eq_max_neg]
    omega
  simpa using (sq_le_sq₀ (by decide : (0 : ℤ) ≤ 1) (abs_nonneg (u - v))).mpr h

private theorem lattice (n : ℕ) : ∃ S : Finset (ℝ × ℝ), S.card = n^2 ∧ IsPacking n S := by
  let I := Finset.Icc (0 : ℤ) ((n : ℤ) - 1)
  have hcard : I.card = n := by simp [I, Int.card_Icc]
  obtain ⟨S, hS, hP⟩ := from_grid (n := n) (m := 1) (by decide) (I ×ˢ I) (by
    intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    obtain ⟨hx₀, hx₁⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hy₀, hy₁⟩ := Finset.mem_Icc.mp hy
    exact ⟨hx₀, by simpa only [one_mul] using hx₁, hy₀, by simpa only [one_mul] using hy₁⟩) (by
    intro p hp q hq hpq
    by_cases h : p.1 = q.1
    · have h' := int_sq_sub (fun he => hpq (Prod.ext h he))
      nlinarith only [h', sq_nonneg (p.1 - q.1)]
    · nlinarith only [int_sq_sub h, sq_nonneg (p.2 - q.2)])
  refine ⟨S, ?_, hP⟩
  simpa [Finset.card_product, hcard, pow_two] using hS

/-- Exact rational-grid constructions for the counts larger than the square lattice. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n ≤ 16 →
  ∃ (m : ℤ) (T : Finset (ℤ × ℤ)), 0 < m ∧ T.card = data.getD (n - 1) 0 ∧
    (∀ p ∈ T, 0 ≤ p.1 ∧ p.1 ≤ m * (n - 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ m * (n - 1)) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → m^2 ≤ (p.1 - q.1)^2 + (p.2 - q.2)^2)

/-- Finite upper certificates permitting the distance loss incurred when rounding. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 16 → ∃ m : ℤ, 3 ≤ m ∧
  ∀ T : Finset (ℤ × ℤ),
    (∀ p ∈ T, 0 ≤ p.1 ∧ p.1 ≤ m * (n - 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ m * (n - 1)) →
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → (m - 2)^2 ≤ (p.1 - q.1)^2 + (p.2 - q.2)^2) →
    T.card ≤ data.getD (n - 1) 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084617.main := by
  intro hl hu n hn hn16
  have lower : ∃ S : Finset (ℝ × ℝ), S.card = data.getD (n - 1) 0 ∧ IsPacking n S := by
    by_cases hn8 : 8 ≤ n
    · obtain ⟨m, T, hm, hT, hbox, hsep⟩ := hl n hn8 hn16
      obtain ⟨S, hS, hP⟩ := from_grid hm T hbox hsep
      exact ⟨S, hS.trans hT, hP⟩
    · have htable : n^2 = data.getD (n - 1) 0 := by
        interval_cases n <;> decide
      rw [← htable]
      exact lattice n
  have upper (S : Finset (ℝ × ℝ)) (hS : IsPacking n S) : S.card ≤ data.getD (n - 1) 0 := by
    by_cases h2 : 2 ≤ n
    · obtain ⟨m, hm, hcap⟩ := hu n h2 hn16
      obtain ⟨T, hT, hb, hs⟩ := rounding hm hS
      exact hT ▸ hcap T hb hs
    · obtain rfl : n = 1 := by omega
      change S.card ≤ 1
      apply Finset.card_le_one_iff.mpr
      intro p q hp hq
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hS.1 p hp
      obtain ⟨h₅, h₆, h₇, h₈⟩ := hS.1 q hq
      exact Prod.ext (by norm_num at *; linarith) (by norm_num at *; linarith)
  change sSup {k : ℕ | ∃ S : Finset (ℝ × ℝ), S.card = k ∧ IsPacking n S} = _
  have hUpper (k : ℕ) (hk : ∃ S : Finset (ℝ × ℝ), S.card = k ∧ IsPacking n S) :
      k ≤ data.getD (n - 1) 0 := by
    obtain ⟨S, rfl, hS⟩ := hk
    exact upper S hS
  exact le_antisymm (csSup_le ⟨_, lower⟩ hUpper) (le_csSup ⟨_, hUpper⟩ lower)

end OMA.R_oeis_a084617_R1
