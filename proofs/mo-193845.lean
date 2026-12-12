import OMAStatements.S_mo_193845

namespace OMA.S_mo_193845.Proof

/-! ### Part 1: Explicit `SL_2(F_5)` Witness and Unimodularity of `expSumP` -/

private theorem part1_sl2_and_expSumP :
    mat5Det mat5X = ⟨1, by decide⟩ ∧
    mat5Det mat5Y = ⟨1, by decide⟩ ∧
    mat5X ≠ mat5One ∧
    mat5Y ≠ mat5One ∧
    mat5Mul mat5X mat5Y ≠ mat5Mul mat5Y mat5X ∧
    mat5Mul (mat5Mul (mat5Mul (mat5Mul mat5X mat5X) mat5Y) (mat5Inv mat5X)) mat5Y = mat5One ∧
    mat5Mul (mat5Mul (mat5Mul (mat5Mul (mat5Mul (mat5Mul mat5X mat5Y) mat5Y) mat5Y) mat5Y) mat5X)
      (mat5Inv mat5Y) = mat5One ∧
    (∀ w : Fin 2 → Int, ∃ c : Fin 2 → Int, expSumP c = w) ∧
    (∀ c₁ c₂ : Fin 2 → Int, expSumP c₁ = expSumP c₂ → c₁ = c₂) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro w
    refine ⟨fun i => match i with
      | ⟨0, _⟩ => -3 * w ⟨0, by decide⟩ + 2 * w ⟨1, by decide⟩
      | ⟨1, _⟩ => 2 * w ⟨0, by decide⟩ - w ⟨1, by decide⟩, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ => simp only [expSumP]; omega
    | ⟨1, _⟩ => simp only [expSumP]; omega
  · intro c₁ c₂ h
    have h0 : c₁ ⟨0, by decide⟩ + 2 * c₁ ⟨1, by decide⟩ =
        c₂ ⟨0, by decide⟩ + 2 * c₂ ⟨1, by decide⟩ := congrFun h ⟨0, by decide⟩
    have h1 : 2 * c₁ ⟨0, by decide⟩ + 3 * c₁ ⟨1, by decide⟩ =
        2 * c₂ ⟨0, by decide⟩ + 3 * c₂ ⟨1, by decide⟩ := congrFun h ⟨1, by decide⟩
    funext i
    match i with
    | ⟨0, _⟩ => omega
    | ⟨1, _⟩ => omega

/-! ### Part 2: Universal Group-Homomorphism Reductions `G(Y) ≅ Z^4` and `G(Z) = 1` -/

private theorem group_inv_one {G : Type} [Group G] : (1 : G)⁻¹ = 1 := by
  calc (1 : G)⁻¹ = (1 : G)⁻¹ * 1 := (mul_one _).symm
    _ = 1 := inv_mul_cancel 1

private theorem comm_eq_one_iff {G : Type} [Group G] (u v : G) :
    comm u v = 1 ↔ u * v = v * u := by
  constructor
  · intro h
    unfold comm at h
    have h1 : u * v * u⁻¹ = v := by
      calc u * v * u⁻¹
          = (u * v * u⁻¹) * (v⁻¹ * v) := by rw [inv_mul_cancel, mul_one]
        _ = (u * v * u⁻¹ * v⁻¹) * v := (mul_assoc _ _ _).symm
        _ = 1 * v := by rw [h]
        _ = v := one_mul v
    calc u * v
        = (u * v) * (u⁻¹ * u) := by rw [inv_mul_cancel, mul_one]
      _ = (u * v * u⁻¹) * u := (mul_assoc _ _ _).symm
      _ = v * u := by rw [h1]
  · intro h
    unfold comm
    rw [h, mul_assoc v u u⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]

private theorem mul_comm_left {G : Type} [Group G] {x y z : G}
    (hx : x * z = z * x) (hy : y * z = z * y) : (x * y) * z = z * (x * y) := by
  calc (x * y) * z = x * (y * z) := mul_assoc x y z
    _ = x * (z * y) := by rw [hy]
    _ = (x * z) * y := by rw [← mul_assoc]
    _ = (z * x) * y := by rw [hx]
    _ = z * (x * y) := mul_assoc z x y

private theorem mul_comm_right {G : Type} [Group G] {x y z : G}
    (hx : x * y = y * x) (hz : x * z = z * x) : x * (y * z) = (y * z) * x :=
  (mul_comm_left hx.symm hz.symm).symm

private theorem inv_comm_left {G : Type} [Group G] {x z : G}
    (hx : x * z = z * x) : x⁻¹ * z = z * x⁻¹ := by
  have h1 : x⁻¹ * (x * z) * x⁻¹ = x⁻¹ * (z * x) * x⁻¹ := by rw [hx]
  rw [← mul_assoc x⁻¹ x z, inv_mul_cancel, one_mul,
    mul_assoc x⁻¹ (z * x) x⁻¹, mul_assoc z x x⁻¹, mul_inv_cancel, mul_one] at h1
  exact h1.symm

private theorem inv_comm_right {G : Type} [Group G] {x z : G}
    (hx : x * z = z * x) : x * z⁻¹ = z⁻¹ * x :=
  (inv_comm_left hx.symm).symm

private theorem comm_commutes {G : Type} [Group G] {a b c d : G}
    (hac : a * c = c * a) (had : a * d = d * a)
    (hbc : b * c = c * b) (hbd : b * d = d * b) :
    comm a b * comm c d = comm c d * comm a b := by
  have ha_cd : a * comm c d = comm c d * a := by
    unfold comm
    exact mul_comm_right (mul_comm_right (mul_comm_right hac had) (inv_comm_right hac))
      (inv_comm_right had)
  have hb_cd : b * comm c d = comm c d * b := by
    unfold comm
    exact mul_comm_right (mul_comm_right (mul_comm_right hbc hbd) (inv_comm_right hbc))
      (inv_comm_right hbd)
  unfold comm
  exact mul_comm_left (mul_comm_left (mul_comm_left ha_cd hb_cd) (inv_comm_left ha_cd))
    (inv_comm_left hb_cd)

private theorem inv_mul_eq_one_iff {G : Type} [Group G] (p q : G) :
    p * q⁻¹ = 1 ↔ p = q := by
  constructor
  · intro h
    calc p = p * (q⁻¹ * q) := by rw [inv_mul_cancel, mul_one]
      _ = (p * q⁻¹) * q := (mul_assoc _ _ _).symm
      _ = 1 * q := by rw [h]
      _ = q := one_mul q
  · intro h
    rw [h, mul_inv_cancel]

private theorem part2_group_reductions (G : Type) [Group G] (x y a b c d τ σ : G) :
    (SatisfiesYRelators x y a b c d τ σ ↔
      (x = 1 ∧ y = 1 ∧ τ = 1 ∧ σ = 1 ∧
        a * b = b * a ∧ a * c = c * a ∧ a * d = d * a ∧
        b * c = c * b ∧ b * d = d * b ∧ c * d = d * c)) ∧
    (SatisfiesZRelators x y a b c d τ σ ↔
      (x = 1 ∧ y = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ τ = 1 ∧ σ = 1)) := by
  have hY : SatisfiesYRelators x y a b c d τ σ ↔
      (x = 1 ∧ y = 1 ∧ τ = 1 ∧ σ = 1 ∧
        a * b = b * a ∧ a * c = c * a ∧ a * d = d * a ∧
        b * c = c * b ∧ b * d = d * b ∧ c * d = d * c) := by
    constructor
    · rintro ⟨hr1, hr2, hac0, had0, hbc0, hbd0, hτr, hσr, hτ, hσ⟩
      have hac : a * c = c * a := (comm_eq_one_iff a c).mp hac0
      have had : a * d = d * a := (comm_eq_one_iff a d).mp had0
      have hbc : b * c = c * b := (comm_eq_one_iff b c).mp hbc0
      have hbd : b * d = d * b := (comm_eq_one_iff b d).mp hbd0
      let u : G := comm a b
      let v : G := comm c d
      have huv : u * v = v * u := comm_commutes hac had hbc hbd
      have huinv_v : u⁻¹ * v = v * u⁻¹ := inv_comm_left huv
      have hτr' : x * u = v := by
        rw [hτ, group_inv_one, one_mul, mul_one] at hτr
        exact (inv_mul_eq_one_iff (x * u) v).mp hτr
      have hx : x = v * u⁻¹ := by
        calc x = x * (u * u⁻¹) := by rw [mul_inv_cancel, mul_one]
          _ = (x * u) * u⁻¹ := (mul_assoc _ _ _).symm
          _ = v * u⁻¹ := by rw [hτr']
      have hxinv : x⁻¹ = u * v⁻¹ := by
        have hmul : x * (u * v⁻¹) = 1 := by
          rw [hx, mul_assoc v u⁻¹ (u * v⁻¹), ← mul_assoc u⁻¹ u v⁻¹, inv_mul_cancel,
            one_mul, mul_inv_cancel]
        calc x⁻¹ = x⁻¹ * 1 := (mul_one x⁻¹).symm
          _ = x⁻¹ * (x * (u * v⁻¹)) := by rw [hmul]
          _ = (x⁻¹ * x) * (u * v⁻¹) := (mul_assoc _ _ _).symm
          _ = u * v⁻¹ := by rw [inv_mul_cancel, one_mul]
      have hσr' : y * u = u * u := by
        rw [hσ, group_inv_one, one_mul, mul_one] at hσr
        exact (inv_mul_eq_one_iff (y * u) (u * u)).mp hσr
      have hy : y = u := by
        calc y = y * (u * u⁻¹) := by rw [mul_inv_cancel, mul_one]
          _ = (y * u) * u⁻¹ := (mul_assoc _ _ _).symm
          _ = (u * u) * u⁻¹ := by rw [hσr']
          _ = u := by rw [mul_assoc, mul_inv_cancel, mul_one]
      have hvu : v * u = 1 := by
        have step : x * x * y * x⁻¹ * y = v * u := by
          rw [hxinv, hx, hy]
          calc v * u⁻¹ * (v * u⁻¹) * u * (u * v⁻¹) * u
              = v * (u⁻¹ * v) * u⁻¹ * u * (u * v⁻¹) * u := by simp only [mul_assoc]
            _ = v * (v * u⁻¹) * u⁻¹ * u * (u * v⁻¹) * u := by rw [huinv_v]
            _ = v * v * (u⁻¹ * (u⁻¹ * u)) * (u * v⁻¹) * u := by simp only [mul_assoc]
            _ = v * v * u⁻¹ * (u * v⁻¹) * u := by rw [inv_mul_cancel, mul_one]
            _ = v * v * (u⁻¹ * u) * v⁻¹ * u := by simp only [mul_assoc]
            _ = v * v * v⁻¹ * u := by rw [inv_mul_cancel, mul_one]
            _ = v * (v * v⁻¹) * u := by simp only [mul_assoc]
            _ = v * u := by rw [mul_inv_cancel, mul_one]
        rw [← step]
        exact hr1
      have hvvu : v * v * u = 1 := by
        have step : x * y * y * y * y * x * y⁻¹ = v * v * u := by
          rw [hx, hy]
          calc v * u⁻¹ * u * u * u * u * (v * u⁻¹) * u⁻¹
              = v * (u⁻¹ * u) * u * u * u * (v * u⁻¹) * u⁻¹ := by simp only [mul_assoc]
            _ = v * u * u * u * (v * u⁻¹) * u⁻¹ := by rw [inv_mul_cancel, mul_one]
            _ = v * (u * (u * (u * v))) * u⁻¹ * u⁻¹ := by simp only [mul_assoc]
            _ = v * (u * (u * (v * u))) * u⁻¹ * u⁻¹ := by rw [huv]
            _ = v * (u * ((u * v) * u)) * u⁻¹ * u⁻¹ := by simp only [mul_assoc]
            _ = v * (u * ((v * u) * u)) * u⁻¹ * u⁻¹ := by rw [huv]
            _ = v * ((u * v) * (u * u)) * u⁻¹ * u⁻¹ := by simp only [mul_assoc]
            _ = v * ((v * u) * (u * u)) * u⁻¹ * u⁻¹ := by rw [huv]
            _ = v * v * u * u * (u * u⁻¹) * u⁻¹ := by simp only [mul_assoc]
            _ = v * v * u * u * u⁻¹ := by rw [mul_inv_cancel, mul_one]
            _ = v * v * u * (u * u⁻¹) := mul_assoc (v * v * u) u u⁻¹
            _ = v * v * u := by rw [mul_inv_cancel, mul_one]
        rw [← step]
        exact hr2
      have hv1 : v = 1 := by
        calc v = v * 1 := (mul_one v).symm
          _ = v * (v * u) := by rw [hvu]
          _ = v * v * u := (mul_assoc v v u).symm
          _ = 1 := hvvu
      have hu1 : u = 1 := by
        rw [hv1, one_mul] at hvu
        exact hvu
      have hx1 : x = 1 := by rw [hx, hv1, hu1, group_inv_one, mul_one]
      have hy1 : y = 1 := by rw [hy, hu1]
      have hab : a * b = b * a := (comm_eq_one_iff a b).mp hu1
      have hcd : c * d = d * c := (comm_eq_one_iff c d).mp hv1
      exact ⟨hx1, hy1, hτ, hσ, hab, hac, had, hbc, hbd, hcd⟩
    · rintro ⟨hx, hy, hτ, hσ, hab, hac, had, hbc, hbd, hcd⟩
      have hab0 : comm a b = 1 := (comm_eq_one_iff a b).mpr hab
      have hac0 : comm a c = 1 := (comm_eq_one_iff a c).mpr hac
      have had0 : comm a d = 1 := (comm_eq_one_iff a d).mpr had
      have hbc0 : comm b c = 1 := (comm_eq_one_iff b c).mpr hbc
      have hbd0 : comm b d = 1 := (comm_eq_one_iff b d).mpr hbd
      have hcd0 : comm c d = 1 := (comm_eq_one_iff c d).mpr hcd
      refine ⟨?_, ?_, hac0, had0, hbc0, hbd0, ?_, ?_, hτ, hσ⟩
      · rw [hx, hy, group_inv_one, one_mul, one_mul, one_mul, one_mul]
      · rw [hx, hy, group_inv_one, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul]
      · rw [hτ, hx, hab0, hcd0, group_inv_one, one_mul, one_mul, one_mul, one_mul]
      · rw [hσ, hy, hab0, mul_one, group_inv_one, one_mul, one_mul, one_mul, group_inv_one]
  refine ⟨hY, ?_⟩
  constructor
  · rintro ⟨hYr, ha, hb, hc, hd⟩
    rcases hY.mp hYr with ⟨hx, hy, hτ, hσ, _, _, _, _, _, _⟩
    exact ⟨hx, hy, ha, hb, hc, hd, hτ, hσ⟩
  · rintro ⟨hx, hy, ha, hb, hc, hd, hτ, hσ⟩
    refine ⟨hY.mpr ⟨hx, hy, hτ, hσ, ?_, ?_, ?_, ?_, ?_, ?_⟩, ha, hb, hc, hd⟩ <;>
      simp only [ha, hb, hc, hd, mul_one]

/-! ### Part 3: Infinite-Order Zero-Divisor Criterion and Pushed-Forward `P`-Fox Injectivity -/

private theorem list_split_or_all {α : Type} (x : α) (xs : List α) :
    ∀ (n : Nat) (s : Fin (n + 1) → α),
      (∀ i, s i = x ∨ s i ∈ xs) →
      (∃ i : Fin (n + 1), s i = x) ∨ (∀ i : Fin (n + 1), s i ∈ xs)
  | 0, s, h =>
    match h ⟨0, Nat.zero_lt_succ 0⟩ with
    | Or.inl hx => Or.inl ⟨⟨0, Nat.zero_lt_succ 0⟩, hx⟩
    | Or.inr hxs => Or.inr (fun ⟨k, hk⟩ => by
        have hk0 : k = 0 := Nat.lt_one_iff.mp hk
        subst hk0
        exact hxs)
  | n + 1, s, h =>
    match list_split_or_all x xs n (fun i => s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
    | Or.inl ⟨i, hi⟩ => Or.inl ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    | Or.inr hall =>
      match h ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ with
      | Or.inl hx => Or.inl ⟨⟨n + 1, Nat.lt_succ_self (n + 1)⟩, hx⟩
      | Or.inr hlast =>
        Or.inr (fun ⟨k, hk⟩ =>
          if hlt : k < n + 1 then hall ⟨k, hlt⟩
          else by
            have heq : k = n + 1 := by omega
            subst heq
            exact hlast)

private theorem no_inj_fin_succ_in_list {α : Type} :
    ∀ (l : List α) (s : Fin (l.length + 1) → α),
      (∀ i, s i ∈ l) →
      (∀ i j : Fin (l.length + 1), i.val < j.val → s i ≠ s j) →
      False
  | [], s, hmem, _ =>
    List.not_mem_nil (hmem ⟨0, Nat.zero_lt_succ 0⟩)
  | x :: xs, s, hmem, hinj => by
    have hmem' : ∀ i : Fin (xs.length + 2), s i = x ∨ s i ∈ xs := fun i =>
      List.mem_cons.mp (hmem i)
    cases list_split_or_all x xs (xs.length + 1) s hmem' with
    | inr hall =>
      exact no_inj_fin_succ_in_list xs
        (fun i => s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i j hij => hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij)
    | inl hex =>
      rcases hex with ⟨i₀, hi₀⟩
      let skip : Fin (xs.length + 1) → Fin (xs.length + 2) := fun k =>
        if hk : k.val < i₀.val then ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
        else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      have hskip_mem : ∀ k : Fin (xs.length + 1), s (skip k) ∈ xs := by
        intro k
        cases hmem' (skip k) with
        | inr h => exact h
        | inl heq =>
          if hk : k.val < i₀.val then
            have hlt : (skip k).val < i₀.val := by simp only [skip, dif_pos hk]; exact hk
            exact False.elim (hinj (skip k) i₀ hlt (heq.trans hi₀.symm))
          else
            have hgt : i₀.val < (skip k).val := by simp only [skip, dif_neg hk]; omega
            exact False.elim (hinj i₀ (skip k) hgt (hi₀.trans heq.symm))
      have hskip_inj : ∀ k₁ k₂ : Fin (xs.length + 1), k₁.val < k₂.val →
          s (skip k₁) ≠ s (skip k₂) := by
        intro k₁ k₂ hlt
        apply hinj (skip k₁) (skip k₂)
        if h1 : k₁.val < i₀.val then
          if h2 : k₂.val < i₀.val then
            simp only [skip, dif_pos h1, dif_pos h2]; exact hlt
          else
            simp only [skip, dif_pos h1, dif_neg h2]; omega
        else
          if h2 : k₂.val < i₀.val then
            omega
          else
            simp only [skip, dif_neg h1, dif_neg h2]; omega
      exact no_inj_fin_succ_in_list xs (fun k => s (skip k)) hskip_mem hskip_inj

private theorem group_pow_add {G : Type} [Group G] (h : G) :
    ∀ m n : Nat, h ^ (m + n) = h ^ m * h ^ n
  | m, 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | m, n + 1 => by
    rw [← Nat.add_assoc, pow_succ, group_pow_add h m n, pow_succ, mul_assoc]

private theorem part3_zero_divisor_and_fox :
    (∀ (G : Type) [Group G] (h : G), HasInfiniteOrder h →
      ∀ (f : G → Int), FinSupported f →
        (∀ g : G, f (g * h⁻¹) = f g) → ∀ g : G, f g = 0) ∧
    (∀ (M : Type) [AddCommGroup M] (c₁ c₂ : M),
      c₁ + (c₂ + c₂) = 0 → (c₁ + c₁) + (c₂ + c₂ + c₂) = 0 → c₁ = 0 ∧ c₂ = 0) := by
  constructor
  · intro G _ h hinf f ⟨supp, hsupp⟩ hinv g
    apply Decidable.byContradiction
    intro hfg
    have hshift : ∀ n : Nat, f (g * h ^ n) = f g := by
      intro n
      induction n with
      | zero => rw [pow_zero, mul_one]
      | succ k ih =>
        have hstep : f ((g * h ^ (k + 1)) * h⁻¹) = f (g * h ^ (k + 1)) := hinv (g * h ^ (k + 1))
        rw [pow_succ, mul_assoc g (h ^ k * h) h⁻¹, mul_assoc (h ^ k) h h⁻¹,
          mul_inv_cancel, mul_one] at hstep
        rw [pow_succ, ← hstep]
        exact ih
    have hmem : ∀ i : Fin (supp.length + 1), g * h ^ i.val ∈ supp := by
      intro i
      apply hsupp
      rw [hshift i.val]
      exact hfg
    have hinj : ∀ i j : Fin (supp.length + 1), i.val < j.val →
        g * h ^ i.val ≠ g * h ^ j.val := by
      intro i j hij heq
      have hpow : h ^ i.val = h ^ j.val := by
        calc h ^ i.val = g⁻¹ * (g * h ^ i.val) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
          _ = g⁻¹ * (g * h ^ j.val) := by rw [heq]
          _ = h ^ j.val := by rw [← mul_assoc, inv_mul_cancel, one_mul]
      have hsplit : j.val = i.val + (j.val - i.val) := by omega
      rw [hsplit, group_pow_add] at hpow
      have hdiff : h ^ (j.val - i.val) = 1 := by
        calc h ^ (j.val - i.val)
            = (h ^ i.val)⁻¹ * (h ^ i.val * h ^ (j.val - i.val)) := by
              rw [← mul_assoc, inv_mul_cancel, one_mul]
          _ = (h ^ i.val)⁻¹ * (h ^ i.val) := by rw [← hpow]
          _ = 1 := inv_mul_cancel (h ^ i.val)
      exact hinf (j.val - i.val) (by omega) hdiff
    exact no_inj_fin_succ_in_list supp (fun i => g * h ^ i.val) hmem hinj
  · intro M _ c₁ c₂ h1 h2
    have h2_re : (c₁ + c₁) + (c₂ + c₂) + (c₂ + c₂) = c₂ := by
      calc (c₁ + c₁) + (c₂ + c₂) + (c₂ + c₂)
          = ((c₁ + c₁) + (c₂ + c₂ + c₂)) + c₂ := by simp only [add_assoc]
        _ = 0 + c₂ := by rw [h2]
        _ = c₂ := zero_add c₂
    have h1_dbl : (c₁ + c₁) + (c₂ + c₂) + (c₂ + c₂) = 0 := by
      calc (c₁ + c₁) + (c₂ + c₂) + (c₂ + c₂)
          = (c₁ + (c₁ + (c₂ + c₂))) + (c₂ + c₂) := by rw [add_assoc c₁ c₁ (c₂ + c₂)]
        _ = (c₁ + ((c₂ + c₂) + c₁)) + (c₂ + c₂) := by rw [add_comm c₁ (c₂ + c₂)]
        _ = ((c₁ + (c₂ + c₂)) + c₁) + (c₂ + c₂) := by rw [← add_assoc c₁ (c₂ + c₂) c₁]
        _ = (c₁ + (c₂ + c₂)) + (c₁ + (c₂ + c₂)) := add_assoc (c₁ + (c₂ + c₂)) c₁ (c₂ + c₂)
        _ = 0 + 0 := by rw [h1]
        _ = 0 := add_zero 0
    have hc2 : c₂ = 0 := h2_re.symm.trans h1_dbl
    have hc1 : c₁ = 0 := by
      rw [hc2, add_zero, add_zero] at h1
      exact h1
    exact ⟨hc1, hc2⟩

/-! ### Part 4: Cellular Homology of `K(Y)` and `K(Z)`, Cockcroft & Identity Property -/

private theorem part4_cellular_homology :
    (∀ u₁ u₂ : Fin 6 → Int, kerYParam u₁ = kerYParam u₂ → u₁ = u₂) ∧
    (∀ v : Fin 10 → Int, (∀ i : Fin 8, bdY v i = 0) ↔ ∃ u : Fin 6 → Int, v = kerYParam u) ∧
    (∀ v : Fin 10 → Int, (∀ i : Fin 8, bdY v i = 0) →
      v ⟨8, by decide⟩ = 0 ∧ v ⟨9, by decide⟩ = 0) ∧
    (∀ w : Fin 8 → Int, ∃ v : Fin 14 → Int, bdZ v = w) ∧
    (∀ u₁ u₂ : Fin 6 → Int, kerZParam u₁ = kerZParam u₂ → u₁ = u₂) ∧
    (∀ v : Fin 14 → Int, (∀ i : Fin 8, bdZ v i = 0) ↔ ∃ u : Fin 6 → Int, v = kerZParam u) ∧
    (∃ v : Fin 14 → Int, (∀ i : Fin 8, bdZ v i = 0) ∧ v ≠ fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ h
    funext i
    match i with
    | ⟨0, _⟩ => exact congrFun h ⟨0, by decide⟩
    | ⟨1, _⟩ => exact congrFun h ⟨1, by decide⟩
    | ⟨2, _⟩ => exact congrFun h ⟨2, by decide⟩
    | ⟨3, _⟩ => exact congrFun h ⟨3, by decide⟩
    | ⟨4, _⟩ => exact congrFun h ⟨4, by decide⟩
    | ⟨5, _⟩ => exact congrFun h ⟨5, by decide⟩
  · intro v
    constructor
    · intro h
      have h0 : v ⟨0, by decide⟩ + 2 * v ⟨1, by decide⟩ + v ⟨6, by decide⟩ = 0 := h ⟨0, by decide⟩
      have h1 : 2 * v ⟨0, by decide⟩ + 3 * v ⟨1, by decide⟩ + v ⟨7, by decide⟩ = 0 := h ⟨1, by decide⟩
      have h6 : v ⟨8, by decide⟩ = 0 := h ⟨6, by decide⟩
      have h7 : v ⟨9, by decide⟩ = 0 := h ⟨7, by decide⟩
      refine ⟨fun j => v ⟨j.val, by omega⟩, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
      | ⟨6, _⟩ => simp only [kerYParam]; omega
      | ⟨7, _⟩ => simp only [kerYParam]; omega
      | ⟨8, _⟩ => simp only [kerYParam]; exact h6
      | ⟨9, _⟩ => simp only [kerYParam]; exact h7
    · rintro ⟨u, rfl⟩ i
      match i with
      | ⟨0, _⟩ => simp only [bdY, kerYParam]; omega
      | ⟨1, _⟩ => simp only [bdY, kerYParam]; omega
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
      | ⟨6, _⟩ => rfl
      | ⟨7, _⟩ => rfl
  · intro v h
    exact ⟨h ⟨6, by decide⟩, h ⟨7, by decide⟩⟩
  · intro w
    refine ⟨fun i => match i with
      | ⟨6, _⟩ => w ⟨0, by decide⟩
      | ⟨7, _⟩ => w ⟨1, by decide⟩
      | ⟨8, _⟩ => w ⟨6, by decide⟩
      | ⟨9, _⟩ => w ⟨7, by decide⟩
      | ⟨10, _⟩ => w ⟨2, by decide⟩
      | ⟨11, _⟩ => w ⟨3, by decide⟩
      | ⟨12, _⟩ => w ⟨4, by decide⟩
      | ⟨13, _⟩ => w ⟨5, by decide⟩
      | _ => 0, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ => simp only [bdZ]; omega
    | ⟨1, _⟩ => simp only [bdZ]; omega
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
    | ⟨6, _⟩ => rfl
    | ⟨7, _⟩ => rfl
  · intro u₁ u₂ h
    funext i
    match i with
    | ⟨0, _⟩ => exact congrFun h ⟨0, by decide⟩
    | ⟨1, _⟩ => exact congrFun h ⟨1, by decide⟩
    | ⟨2, _⟩ => exact congrFun h ⟨2, by decide⟩
    | ⟨3, _⟩ => exact congrFun h ⟨3, by decide⟩
    | ⟨4, _⟩ => exact congrFun h ⟨4, by decide⟩
    | ⟨5, _⟩ => exact congrFun h ⟨5, by decide⟩
  · intro v
    constructor
    · intro h
      have h0 : v ⟨0, by decide⟩ + 2 * v ⟨1, by decide⟩ + v ⟨6, by decide⟩ = 0 := h ⟨0, by decide⟩
      have h1 : 2 * v ⟨0, by decide⟩ + 3 * v ⟨1, by decide⟩ + v ⟨7, by decide⟩ = 0 := h ⟨1, by decide⟩
      have h2 : v ⟨10, by decide⟩ = 0 := h ⟨2, by decide⟩
      have h3 : v ⟨11, by decide⟩ = 0 := h ⟨3, by decide⟩
      have h4 : v ⟨12, by decide⟩ = 0 := h ⟨4, by decide⟩
      have h5 : v ⟨13, by decide⟩ = 0 := h ⟨5, by decide⟩
      have h6 : v ⟨8, by decide⟩ = 0 := h ⟨6, by decide⟩
      have h7 : v ⟨9, by decide⟩ = 0 := h ⟨7, by decide⟩
      refine ⟨fun j => v ⟨j.val, by omega⟩, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
      | ⟨6, _⟩ => simp only [kerZParam]; omega
      | ⟨7, _⟩ => simp only [kerZParam]; omega
      | ⟨8, _⟩ => simp only [kerZParam]; exact h6
      | ⟨9, _⟩ => simp only [kerZParam]; exact h7
      | ⟨10, _⟩ => simp only [kerZParam]; exact h2
      | ⟨11, _⟩ => simp only [kerZParam]; exact h3
      | ⟨12, _⟩ => simp only [kerZParam]; exact h4
      | ⟨13, _⟩ => simp only [kerZParam]; exact h5
    · rintro ⟨u, rfl⟩ i
      match i with
      | ⟨0, _⟩ => simp only [bdZ, kerZParam]; omega
      | ⟨1, _⟩ => simp only [bdZ, kerZParam]; omega
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
      | ⟨6, _⟩ => rfl
      | ⟨7, _⟩ => rfl
  · refine ⟨kerZParam (fun i => if i.val = 0 then 1 else 0), ?_, ?_⟩
    · intro i
      match i with
      | ⟨0, _⟩ => simp only [bdZ, kerZParam]; omega
      | ⟨1, _⟩ => simp only [bdZ, kerZParam]; omega
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
      | ⟨6, _⟩ => rfl
      | ⟨7, _⟩ => rfl
    · intro h
      have h0 : (1 : Int) = 0 := congrFun h ⟨0, by decide⟩
      omega

/-! ### Part 5: General Cockcroft / `H_2`-Obstruction -/

private theorem part5_obstruction :
    (∀ (P₂ H₂ P₃ H₃ : Type) [Zero P₃] [Zero H₂] [Zero H₃]
      (h₂ : P₂ → H₂) (h₃ : P₃ → H₃) (g_pi : P₂ → P₃) (g_H : H₂ → H₃),
      h₃ 0 = 0 →
      (∀ x y : H₂, g_H x = g_H y → x = y) →
      g_H 0 = 0 →
      (∀ α : P₂, g_H (h₂ α) = h₃ (g_pi α)) →
      (∀ α : P₂, g_pi α = 0) →
      ∀ α : P₂, h₂ α = 0) ∧
    (∀ (m n : Nat) (bd : (Fin m → Int) → (Fin n → Int))
      (_ : ∀ v w : Fin m → Int, ∀ k : Int,
        ∀ i : Fin n, bd (fun j => v j - k * w j) i = bd v i - k * bd w i)
      (r₀ : Fin m) (a₀ : Fin n) (w : Fin m → Int),
      (∀ i : Fin n, bd (fun j => if j = r₀ then 1 else 0) i = if i = a₀ then 2 else 0) →
      (∀ i : Fin n, bd w i = if i = a₀ then 1 else 0) →
      ∃ z : Fin m → Int, (∀ i : Fin n, bd z i = 0) ∧ z r₀ ≠ 0) := by
  constructor
  · intro P₂ H₂ P₃ H₃ _ _ _ h₂ h₃ g_pi g_H hh3 hgH_inj hgH0 hnat hgpi α
    have hEq : g_H (h₂ α) = g_H 0 := by
      rw [hnat α, hgpi α, hh3, hgH0]
    exact hgH_inj (h₂ α) 0 hEq
  · intro m n bd hlin r₀ a₀ w hr₀ hw
    refine ⟨fun j => (if j = r₀ then 1 else 0) - 2 * w j, ?_, ?_⟩
    · intro i
      rw [hlin (fun j => if j = r₀ then 1 else 0) w 2 i, hr₀ i, hw i]
      if hi : i = a₀ then
        simp only [if_pos hi]; omega
      else
        simp only [if_neg hi]; omega
    · intro h
      simp only [↓reduceIte] at h
      omega

end OMA.S_mo_193845.Proof

theorem OMA.solution : type_of% @OMA.S_mo_193845.main :=
  ⟨OMA.S_mo_193845.Proof.part1_sl2_and_expSumP,
    OMA.S_mo_193845.Proof.part2_group_reductions,
    OMA.S_mo_193845.Proof.part3_zero_divisor_and_fox,
    OMA.S_mo_193845.Proof.part4_cellular_homology,
    OMA.S_mo_193845.Proof.part5_obstruction⟩
