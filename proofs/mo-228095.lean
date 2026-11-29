import OMAStatements.S_mo_228095

-- Problem: mo-228095 (statement written in this run, statements/mo-228095.lean)
-- Credit: @julianibarz

namespace OMA.Mo228095

open OMA.S_mo_228095
open scoped BigOperators

private def ordered (a b c : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p ∈ solutions a b c |
    (b : ℝ) / p.2.1 ≤ (a : ℝ) / p.1 ∧ (c : ℝ) / p.2.2 ≤ (b : ℝ) / p.2.1}

private lemma solution_unique {a b c : ℕ} (hc : 0 < c)
    {p q : ℕ × ℕ × ℕ} (hp : p ∈ solutions a b c) (hq : q ∈ solutions a b c)
    (hx : p.1 = q.1) (hy : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨x, y, z⟩
  rcases q with ⟨x', y', z'⟩
  change x = x' at hx
  change y = y' at hy
  subst x'
  subst y'
  rcases hp with ⟨_, _, hz, hp⟩
  rcases hq with ⟨_, _, hz', hq⟩
  have h : (c : ℝ) / z = (c : ℝ) / z' := by
    change (a : ℝ) / x + (b : ℝ) / y + (c : ℝ) / z = 1 at hp
    change (a : ℝ) / x + (b : ℝ) / y + (c : ℝ) / z' = 1 at hq
    linarith
  have he := (div_eq_div_iff (show (z : ℝ) ≠ 0 by positivity)
    (show (z' : ℝ) ≠ 0 by positivity)).mp h
  have hzEq : (z : ℝ) = z' := by
    have hcR : (c : ℝ) ≠ 0 := by positivity
    exact (mul_left_cancel₀ hcR he).symm
  have : z = z' := by exact_mod_cast hzEq
  subst z'
  rfl

private lemma ordered_geometry {a b c x y z : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hp : (x, y, z) ∈ ordered a b c) :
    a < x ∧ x ≤ 3 * a ∧
    (b : ℝ) * x / ((x : ℝ) - a) < y ∧
    (y : ℝ) ≤ 2 * b * x / ((x : ℝ) - a) ∧
    (b : ℝ) * x ≤ (a : ℝ) * y := by
  rcases hp with ⟨⟨hx, hy, hz, he⟩, hba, hcb⟩
  change (a : ℝ) / x + (b : ℝ) / y + (c : ℝ) / z = 1 at he
  change (b : ℝ) / y ≤ (a : ℝ) / x at hba
  change (c : ℝ) / z ≤ (b : ℝ) / y at hcb
  have px : (0 : ℝ) < x := by positivity
  have py : (0 : ℝ) < y := by positivity
  have pb : (0 : ℝ) < (b : ℝ) / y := by positivity
  have pc : (0 : ℝ) < (c : ℝ) / z := by positivity
  have hax : (a : ℝ) < x := by
    have h : (a : ℝ) / x < 1 := by linarith
    simpa using (div_lt_iff₀ px).mp h
  have h3x : (x : ℝ) ≤ 3 * a := by
    have h : (1 : ℝ) ≤ (3 * a) / x := by rw [mul_div_assoc]; linarith
    simpa using (le_div_iff₀ px).mp h
  have hd : 0 < (x : ℝ) - a := sub_pos.mpr hax
  have hr : ((x : ℝ) - a) / x = 1 - (a : ℝ) / x := by
    rw [sub_div, div_self px.ne']
  have hl : (b : ℝ) / y < ((x : ℝ) - a) / x := by rw [hr]; linarith
  have hu : ((x : ℝ) - a) / x ≤ (2 * b) / y := by
    rw [hr, mul_div_assoc]
    linarith
  refine ⟨by exact_mod_cast hax, by exact_mod_cast h3x, ?_, ?_, ?_⟩
  · exact (div_lt_iff₀ hd).mpr (by simpa [mul_comm] using (div_lt_div_iff₀ py px).mp hl)
  · exact (le_div_iff₀ hd).mpr (by simpa [mul_comm] using (div_le_div_iff₀ px py).mp hu)
  · exact (div_le_div_iff₀ py px).mp hba

-- The open left endpoint gives a rounding loss of at most one half.
private lemma card_interval (r : ℝ) (hr : 0 ≤ r) :
    ((Finset.Ioc ⌊r⌋₊ ⌊2 * r⌋₊).card : ℝ) ≤ r + 1 / 2 := by
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
  have hupper := Nat.floor_le (show 0 ≤ 2 * r by positivity)
  have hlower := Nat.lt_floor_add_one r
  have h : ⌊2 * r⌋₊ < 2 * ⌊r⌋₊ + 2 := by
    apply (Nat.floor_lt (show 0 ≤ 2 * r by positivity)).2
    push_cast
    linarith
  have h' : (⌊2 * r⌋₊ : ℝ) ≤ 2 * (⌊r⌋₊ : ℝ) + 1 := by
    exact_mod_cast (show ⌊2 * r⌋₊ ≤ 2 * ⌊r⌋₊ + 1 by omega)
  linarith

private noncomputable def firstChoices (a b k : ℕ) : Finset ℕ :=
  let r : ℝ := b + (a : ℝ) * b / (k + 1)
  Finset.Ioc ⌊r⌋₊ ⌊2 * r⌋₊

private lemma firstChoices_total (a b : ℕ) :
    ((∑ k ∈ Finset.range a, (firstChoices a b k).card : ℕ) : ℝ) ≤
      (a : ℝ) * b * (2 + Real.log a) + a / 2 := by
  have hH : ∑ k ∈ Finset.range a, (1 : ℝ) / (k + 1) ≤ 1 + Real.log a := by
    simpa [harmonic] using harmonic_le_one_add_log a
  push_cast
  calc
    _ ≤ ∑ k ∈ Finset.range a, ((b : ℝ) + 1 / 2 + (a : ℝ) * b * (1 / (k + 1))) := by
      apply Finset.sum_le_sum
      intro k _
      unfold firstChoices
      dsimp only
      exact (card_interval ((b : ℝ) + (a : ℝ) * b / (k + 1)) (by positivity)).trans_eq (by ring)
    _ = a * ((b : ℝ) + 1 / 2) + (a : ℝ) * b * ∑ k ∈ Finset.range a, (1 : ℝ) / (k + 1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hH (show (0 : ℝ) ≤ (a : ℝ) * b by positivity)
      linarith

private def early (a b c : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p ∈ ordered a b c | p.1 ≤ 2 * a}

private def late (a b c : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p ∈ ordered a b c | 2 * a < p.1}

private lemma count_via_finset {α β : Type} {s : Set α} (f : α → β) (t : Finset β)
    (hm : Set.MapsTo f s (t : Set β)) (hi : Set.InjOn f s) :
    s.Finite ∧ (s.ncard : ℝ) ≤ t.card := by
  refine ⟨Set.Finite.of_injOn hm hi t.finite_toSet, ?_⟩
  exact_mod_cast (Set.ncard_le_ncard_of_injOn f hm hi t.finite_toSet).trans_eq
    (Set.ncard_coe_finset t)

private lemma early_count (a b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    (early a b c).Finite ∧
      ((early a b c).ncard : ℝ) ≤ (a : ℝ) * b * (2 + Real.log a) + a / 2 := by
  let f : (ℕ × ℕ × ℕ) → Σ _ : ℕ, ℕ := fun p => ⟨p.1 - a - 1, p.2.1⟩
  let t := (Finset.range a).sigma (firstChoices a b)
  have hm : Set.MapsTo f (early a b c) (t : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨x, y, z⟩ ⟨hp, hx⟩
    change x ≤ 2 * a at hx
    obtain ⟨hax, _, hlo, hhi, _⟩ := ordered_geometry hb hc hp
    change ⟨x - a - 1, y⟩ ∈ t
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_range.2 (by change x - a - 1 < a; omega), ?_⟩
    change y ∈ firstChoices a b (x - a - 1)
    have hxn : x = a + (x - a - 1) + 1 := by omega
    have hxr : (x : ℝ) = a + ((x - a - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hxn
    have hk : (0 : ℝ) < ((x - a - 1 : ℕ) : ℝ) + 1 := by positivity
    have hr : (b : ℝ) * x / ((x : ℝ) - a) =
        b + (a : ℝ) * b / (((x - a - 1 : ℕ) : ℝ) + 1) := by
      have hden : (x : ℝ) - a = ((x - a - 1 : ℕ) : ℝ) + 1 := by linarith only [hxr]
      rw [hden, hxr]
      field_simp [hk.ne']
      ring
    have hr0 : (0 : ℝ) ≤ (b : ℝ) * x / ((x : ℝ) - a) :=
      div_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast hax.le))
    have hhi' : (y : ℝ) ≤ 2 * ((b : ℝ) * x / ((x : ℝ) - a)) := by
      convert hhi using 1
      ring
    unfold firstChoices
    dsimp only
    rw [← hr, Finset.mem_Ioc]
    exact ⟨(Nat.floor_lt hr0).2 hlo, Nat.le_floor hhi'⟩
  have hi : Set.InjOn f (early a b c) := by
    rintro ⟨x, y, z⟩ ⟨hp, _⟩ ⟨x', y', z'⟩ ⟨hq, _⟩ he
    have hx := (ordered_geometry hb hc hp).1
    have hx' := (ordered_geometry hb hc hq).1
    have he' : x - a - 1 = x' - a - 1 := congrArg Sigma.fst he
    have hy : y = y' := congrArg (fun p : Σ _ : ℕ, ℕ => p.snd) he
    exact solution_unique hc hp.1 hq.1 (by change x = x'; omega) hy
  obtain ⟨hf, hcard⟩ := count_via_finset f t hm hi
  refine ⟨hf, hcard.trans ?_⟩
  simpa only [t, Finset.card_sigma] using firstChoices_total a b

private lemma late_geometry {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : (x, y, z) ∈ late a b c) :
    x ≤ 3 * a ∧ 2 * b < y ∧ y < 4 * b ∧
    (b : ℝ) * ((x : ℝ) - 2 * a) ≤ (a : ℝ) * ((y : ℝ) - 2 * b) ∧
    (b : ℝ) * ((x : ℝ) - 2 * a) ≤ (a : ℝ) * (4 * b - (y : ℝ)) := by
  obtain ⟨hs, hx⟩ := hp
  change 2 * a < x at hx
  obtain ⟨hax, h3x, _, hhi, hlo⟩ := ordered_geometry hb hc hs
  have haR : (0 : ℝ) < a := by positivity
  have hbR : (0 : ℝ) < b := by positivity
  have hL : 2 * (a : ℝ) < x := by exact_mod_cast hx
  have hU : (x : ℝ) ≤ 3 * a := by exact_mod_cast h3x
  have hd : 0 < (x : ℝ) - a := sub_pos.mpr (by exact_mod_cast hax)
  have hchord : 2 * (a : ℝ) * x / ((x : ℝ) - a) ≤ 6 * a - (x : ℝ) := by
    apply (div_le_iff₀ hd).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL.le) (sub_nonneg.mpr hU)]
  have hupper : (a : ℝ) * y ≤ (b : ℝ) * (6 * a - x) := calc
    (a : ℝ) * y ≤ (a : ℝ) * (2 * b * x / ((x : ℝ) - a)) :=
      mul_le_mul_of_nonneg_left hhi haR.le
    _ = (b : ℝ) * (2 * (a : ℝ) * x / ((x : ℝ) - a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hchord hbR.le
  have hpos := mul_pos hbR (sub_pos.mpr hL)
  have hyl : (2 : ℝ) * b < y := by
    by_contra! h
    nlinarith only [hlo, hpos, mul_nonneg haR.le (sub_nonneg.mpr h)]
  have hyu : (y : ℝ) < 4 * b := by
    by_contra! h
    nlinarith only [hupper, hpos, mul_nonneg haR.le (sub_nonneg.mpr h)]
  exact ⟨h3x, by exact_mod_cast hyl, by exact_mod_cast hyu,
    by nlinarith only [hlo], by nlinarith only [hupper]⟩

private lemma opposite_impossible {a b x y x' y' : ℕ} (hb : 0 < b)
    (h₁ : (b : ℝ) * ((x : ℝ) - 2 * a) ≤ (a : ℝ) * ((y : ℝ) - 2 * b))
    (h₂ : (b : ℝ) * ((x' : ℝ) - 2 * a) ≤ (a : ℝ) * (4 * b - (y' : ℝ)))
    (hx : x + x' = 5 * a + 1) (hy : y' = y + b) : False := by
  have hxR : (x : ℝ) + x' = 5 * a + 1 := by exact_mod_cast hx
  have hyR : (y' : ℝ) = y + b := by exact_mod_cast hy
  have hbR : (0 : ℝ) < b := by positivity
  nlinarith only [h₁, h₂, hbR,
    congrArg (fun u : ℝ => (b : ℝ) * u) hxR,
    congrArg (fun u : ℝ => (a : ℝ) * u) hyR]

private lemma late_count (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (late a b c).Finite ∧ ((late a b c).ncard : ℝ) ≤ (a : ℝ) * b := by
  -- Fold the two halves of the y interval into a rectangle, reversing the x index in one half.
  let f : (ℕ × ℕ × ℕ) → ℕ × ℕ := fun p =>
    if p.2.1 ≤ 3 * b then (p.1 - 2 * a, p.2.1 - 2 * b)
    else (3 * a + 1 - p.1, p.2.1 - 3 * b)
  let t := (Finset.Icc 1 a) ×ˢ (Finset.Icc 1 b)
  have hm : Set.MapsTo f (late a b c) (t : Set (ℕ × ℕ)) := by
    rintro ⟨x, y, z⟩ hp
    obtain ⟨hx, hyl, hyu, _, _⟩ := late_geometry ha hb hc hp
    have hxl : 2 * a < x := hp.2
    change f (x, y, z) ∈ t
    simp only [f, t, Finset.mem_product, Finset.mem_Icc]
    split <;> simp only <;> omega
  have hi : Set.InjOn f (late a b c) := by
    rintro ⟨x, y, z⟩ hp ⟨x', y', z'⟩ hq he
    obtain ⟨hxu, hyl, _, hlow, hup⟩ := late_geometry ha hb hc hp
    obtain ⟨hxu', hyl', _, hlow', hup'⟩ := late_geometry ha hb hc hq
    have hx : 2 * a < x := hp.2
    have hx' : 2 * a < x' := hq.2
    change (if y ≤ 3 * b then (x - 2 * a, y - 2 * b) else (3 * a + 1 - x, y - 3 * b)) =
      (if y' ≤ 3 * b then (x' - 2 * a, y' - 2 * b) else (3 * a + 1 - x', y' - 3 * b)) at he
    by_cases hy : y ≤ 3 * b <;> by_cases hy' : y' ≤ 3 * b <;>
      simp only [hy, hy', if_true, if_false, Prod.mk.injEq] at he
    · exact solution_unique hc hp.1.1 hq.1.1 (by change x = x'; omega)
        (by change y = y'; omega)
    · exact (opposite_impossible hb hlow hup' (by omega) (by omega)).elim
    · exact (opposite_impossible hb hlow' hup (by omega) (by omega)).elim
    · exact solution_unique hc hp.1.1 hq.1.1 (by change x = x'; omega)
        (by change y = y'; omega)
  obtain ⟨hf, hcard⟩ := count_via_finset f t hm hi
  refine ⟨hf, hcard.trans_eq ?_⟩
  simp only [t, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]

private lemma ordered_count (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (ordered a b c).Finite ∧
      ((ordered a b c).ncard : ℝ) ≤ (a : ℝ) * b * (3 + Real.log (2 * a)) := by
  have hsplit : ordered a b c = early a b c ∪ late a b c := by
    ext p
    constructor
    · intro hp
      exact (le_or_gt p.1 (2 * a)).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩)
    · rintro (hp | hp) <;> exact hp.1
  obtain ⟨he, hecard⟩ := early_count a b c hb hc
  obtain ⟨hl, hlcard⟩ := late_count a b c ha hb hc
  have hu := Set.ncard_union_le (early a b c) (late a b c)
  rw [hsplit]
  refine ⟨he.union hl, ?_⟩
  have hcard :
      (((early a b c ∪ late a b c).ncard : ℕ) : ℝ) ≤
        ((early a b c).ncard : ℝ) + (late a b c).ncard := by exact_mod_cast hu
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hhalf : (a : ℝ) / 2 ≤ (a : ℝ) * b * Real.log 2 := by
    have h := mul_le_mul hbR hlog (by norm_num) (by positivity : (0 : ℝ) ≤ b)
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ a by positivity)
    linarith
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith

private def reorder (i : Fin 6) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match i.val with
  | 0 => p
  | 1 => (p.1, p.2.2, p.2.1)
  | 2 => (p.2.1, p.1, p.2.2)
  | 3 => (p.2.1, p.2.2, p.1)
  | 4 => (p.2.2, p.1, p.2.1)
  | _ => (p.2.2, p.2.1, p.1)

private lemma reorder_injective (i : Fin 6) : Function.Injective (reorder i) := by
  fin_cases i <;> rintro ⟨x, y, z⟩ ⟨u, v, w⟩ h <;>
    simp [reorder] at h ⊢ <;> tauto

private def sector (p : ℕ × ℕ × ℕ) (i : Fin 6) : Set (ℕ × ℕ × ℕ) :=
  let q := reorder i p
  reorder i ⁻¹' ordered q.1 q.2.1 q.2.2

private lemma cover (a b c : ℕ) :
    solutions a b c ⊆ ⋃ i, sector (a, b, c) i := by
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, he⟩
  change (a : ℝ) / x + (b : ℝ) / y + (c : ℝ) / z = 1 at he
  apply Set.mem_iUnion.2
  rcases le_total ((b : ℝ) / y) ((a : ℝ) / x) with hba | hab
  · rcases le_total ((c : ℝ) / z) ((b : ℝ) / y) with hcb | hbc
    · exact ⟨0, ⟨⟨hx, hy, hz, he⟩, hba, hcb⟩⟩
    · rcases le_total ((c : ℝ) / z) ((a : ℝ) / x) with hca | hac
      · refine ⟨1, ⟨⟨hx, hz, hy, ?_⟩, hca, hbc⟩⟩
        change (a : ℝ) / x + (c : ℝ) / z + (b : ℝ) / y = 1
        linarith
      · refine ⟨4, ⟨⟨hz, hx, hy, ?_⟩, hac, hba⟩⟩
        change (c : ℝ) / z + (a : ℝ) / x + (b : ℝ) / y = 1
        linarith
  · rcases le_total ((c : ℝ) / z) ((a : ℝ) / x) with hca | hac
    · refine ⟨2, ⟨⟨hy, hx, hz, ?_⟩, hab, hca⟩⟩
      change (b : ℝ) / y + (a : ℝ) / x + (c : ℝ) / z = 1
      linarith
    · rcases le_total ((c : ℝ) / z) ((b : ℝ) / y) with hcb | hbc
      · refine ⟨3, ⟨⟨hy, hz, hx, ?_⟩, hcb, hac⟩⟩
        change (b : ℝ) / y + (c : ℝ) / z + (a : ℝ) / x = 1
        linarith
      · refine ⟨5, ⟨⟨hz, hy, hx, ?_⟩, hbc, hab⟩⟩
        change (c : ℝ) / z + (b : ℝ) / y + (a : ℝ) / x = 1
        linarith

private lemma coefficient_bounds (a b c : ℕ) (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (i : Fin 6) :
    let q := reorder i (a, b, c)
    0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧ q.1 ≤ a ∧ q.1 * q.2.1 ≤ a * b := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hca : c ≤ a := hcb.trans hba
  have h₁ : a * c ≤ a * b := Nat.mul_le_mul_left a hcb
  have h₂ : b * c ≤ a * b := by
    simpa only [Nat.mul_comm b a] using Nat.mul_le_mul_left b hca
  fin_cases i <;> simp [reorder, *, Nat.mul_comm]

private lemma sector_count (a b c : ℕ) (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (i : Fin 6) :
    (sector (a, b, c) i).Finite ∧
      ((sector (a, b, c) i).ncard : ℝ) ≤ (a : ℝ) * b * (3 + Real.log (2 * a)) := by
  let q := reorder i (a, b, c)
  obtain ⟨hx, hy, hz, hxa, hxy⟩ := coefficient_bounds a b c hc hcb hba i
  obtain ⟨hf, hcard⟩ := ordered_count q.1 q.2.1 q.2.2 hx hy hz
  have hm : Set.MapsTo (reorder i) (sector (a, b, c) i) (ordered q.1 q.2.1 q.2.2) :=
    fun _ hp => hp
  have hi : Set.InjOn (reorder i) (sector (a, b, c) i) := (reorder_injective i).injOn
  refine ⟨Set.Finite.of_injOn hm hi hf, ?_⟩
  have hle : ((sector (a, b, c) i).ncard : ℝ) ≤ ((ordered q.1 q.2.1 q.2.2).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard_of_injOn (reorder i) hm hi hf
  have hxaR : (q.1 : ℝ) ≤ a := by exact_mod_cast hxa
  have hxyR : (q.1 : ℝ) * q.2.1 ≤ (a : ℝ) * b := by exact_mod_cast hxy
  have hpos : (0 : ℝ) < 2 * (q.1 : ℝ) := by positivity
  have hlog : Real.log (2 * (q.1 : ℝ)) ≤ Real.log (2 * (a : ℝ)) :=
    Real.strictMonoOn_log.monotoneOn hpos
      (show (0 : ℝ) < 2 * (a : ℝ) by linarith) (by linarith)
  have hnn : 0 ≤ Real.log (2 * (q.1 : ℝ)) := Real.log_nonneg (by
    have hxR : (1 : ℝ) ≤ q.1 := by exact_mod_cast (show 1 ≤ q.1 from hx)
    linarith)
  exact hle.trans (hcard.trans (mul_le_mul hxyR (by linarith) (by linarith) (by positivity)))

end OMA.Mo228095

open OMA.Mo228095 OMA.S_mo_228095

theorem OMA.solution : type_of% @OMA.S_mo_228095.main := by
  intro a b c hc hcb hba
  have hf : (⋃ i, sector (a, b, c) i).Finite :=
    Set.finite_iUnion fun i => (sector_count a b c hc hcb hba i).1
  refine ⟨hf.subset (cover a b c), ?_⟩
  have h₁ : ((solutions a b c).ncard : ℝ) ≤ ((⋃ i, sector (a, b, c) i).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard (cover a b c) hf
  have h₂ : ((⋃ i, sector (a, b, c) i).ncard : ℝ) ≤
      ∑ i, ((sector (a, b, c) i).ncard : ℝ) := by
    exact_mod_cast Set.ncard_iUnion_le_of_fintype (sector (a, b, c))
  calc
    _ ≤ ∑ i, ((sector (a, b, c) i).ncard : ℝ) := h₁.trans h₂
    _ ≤ ∑ _i : Fin 6, (a : ℝ) * b * (3 + Real.log (2 * a)) :=
      Finset.sum_le_sum fun i _ => (sector_count a b c hc hcb hba i).2
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
