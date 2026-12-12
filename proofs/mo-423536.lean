import OMAStatements.S_mo_423536

namespace OMA.P_mo_423536

open OMA.S_mo_423536

private theorem hurwitz_ext {p q : Hurwitz}
    (h0 : p.x0 = q.x0) (h1 : p.x1 = q.x1) (h2 : p.x2 = q.x2) (h3 : p.x3 = q.x3) : p = q := by
  cases p; cases q
  simp only [Hurwitz.mk.injEq]
  exact ⟨h0, h1, h2, h3⟩

private theorem hmul_assoc (p q r : Hurwitz) :
    hmul (hmul p q) r = hmul p (hmul q r) := by
  apply hurwitz_ext <;> simp only [hmul] <;> grind

private theorem hmul_one (q : Hurwitz) : hmul hOne q = q ∧ hmul q hOne = q := by
  constructor <;> (apply hurwitz_ext <;> simp only [hmul, hOne] <;> grind)

private theorem hmul_conj (q : Hurwitz) :
    hmul q (hconj q) = ⟨nrd q, 0, 0, 0⟩ ∧ hmul (hconj q) q = ⟨nrd q, 0, 0, 0⟩ := by
  constructor <;> (apply hurwitz_ext <;> simp only [hmul, hconj, nrd] <;> grind)

private theorem nrd_hmul (p q : Hurwitz) : nrd (hmul p q) = nrd p * nrd q := by
  simp only [nrd, hmul]
  grind

private theorem four_nrd (q : Hurwitz) :
    4 * nrd q = (2 * q.x0 + q.x3) * (2 * q.x0 + q.x3) +
      (2 * q.x1 + q.x3) * (2 * q.x1 + q.x3) +
      (2 * q.x2 + q.x3) * (2 * q.x2 + q.x3) + q.x3 * q.x3 := by
  simp only [nrd]
  grind

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by grind
    rw [heq]
    exact Int.mul_nonneg h' h'

private theorem int_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with ha | ha <;> exact ha

private theorem nrd_nonneg_and_zero (q : Hurwitz) :
    0 ≤ nrd q ∧ (nrd q = 0 ↔ q = hZero) := by
  have h4 := four_nrd q
  have s0 := int_sq_nonneg (2 * q.x0 + q.x3)
  have s1 := int_sq_nonneg (2 * q.x1 + q.x3)
  have s2 := int_sq_nonneg (2 * q.x2 + q.x3)
  have s3 := int_sq_nonneg q.x3
  refine ⟨by omega, ⟨fun hz => ?_, fun hq => by rw [hq]; rfl⟩⟩
  have hz0 : (2 * q.x0 + q.x3) * (2 * q.x0 + q.x3) = 0 := by omega
  have hz1 : (2 * q.x1 + q.x3) * (2 * q.x1 + q.x3) = 0 := by omega
  have hz2 : (2 * q.x2 + q.x3) * (2 * q.x2 + q.x3) = 0 := by omega
  have hz3 : q.x3 * q.x3 = 0 := by omega
  have e0 := int_sq_eq_zero hz0
  have e1 := int_sq_eq_zero hz1
  have e2 := int_sq_eq_zero hz2
  have e3 := int_sq_eq_zero hz3
  apply hurwitz_ext <;> simp only [hZero] <;> omega

private theorem hmul_scalar_right (u : Hurwitz) (c : Int) :
    hmul u ⟨c, 0, 0, 0⟩ = ⟨u.x0 * c, u.x1 * c, u.x2 * c, u.x3 * c⟩ := by
  apply hurwitz_ext <;> simp only [hmul] <;> grind

private theorem hmul_right_cancel (q u v : Hurwitz) (hq : 0 < nrd q)
    (heq : hmul u q = hmul v q) : u = v := by
  have h1 : (⟨u.x0 * nrd q, u.x1 * nrd q, u.x2 * nrd q, u.x3 * nrd q⟩ : Hurwitz) =
      ⟨v.x0 * nrd q, v.x1 * nrd q, v.x2 * nrd q, v.x3 * nrd q⟩ := by
    have h' : hmul (hmul u q) (hconj q) = hmul (hmul v q) (hconj q) := by rw [heq]
    rw [hmul_assoc, hmul_assoc, (hmul_conj q).1, hmul_scalar_right, hmul_scalar_right] at h'
    exact h'
  have hne : nrd q ≠ 0 := by omega
  have e0 : u.x0 * nrd q = v.x0 * nrd q := congrArg Hurwitz.x0 h1
  have e1 : u.x1 * nrd q = v.x1 * nrd q := congrArg Hurwitz.x1 h1
  have e2 : u.x2 * nrd q = v.x2 * nrd q := congrArg Hurwitz.x2 h1
  have e3 : u.x3 * nrd q = v.x3 * nrd q := congrArg Hurwitz.x3 h1
  exact hurwitz_ext (Int.eq_of_mul_eq_mul_right hne e0)
    (Int.eq_of_mul_eq_mul_right hne e1)
    (Int.eq_of_mul_eq_mul_right hne e2)
    (Int.eq_of_mul_eq_mul_right hne e3)

private theorem int_sq_le_four {a : Int} (h : a * a ≤ 4) : -2 ≤ a ∧ a ≤ 2 := by
  constructor
  · by_cases hlt : -2 ≤ a
    · exact hlt
    · have h1 : 3 ≤ -a := by omega
      have h2 : 9 ≤ (-a) * (-a) := Int.mul_le_mul h1 h1 (by omega) (by omega)
      have h3 : (-a) * (-a) = a * a := by grind
      omega
  · by_cases hgt : a ≤ 2
    · exact hgt
    · have h1 : 3 ≤ a := by omega
      have h2 : 9 ≤ a * a := Int.mul_le_mul h1 h1 (by omega) (by omega)
      omega

private theorem mem_hurwitzUnits_iff (q : Hurwitz) :
    nrd q = 1 ↔ q ∈ hurwitzUnits := by
  constructor
  · intro hn
    have h4 := four_nrd q
    rw [hn] at h4
    have s0 := int_sq_nonneg (2 * q.x0 + q.x3)
    have s1 := int_sq_nonneg (2 * q.x1 + q.x3)
    have s2 := int_sq_nonneg (2 * q.x2 + q.x3)
    have s3 := int_sq_nonneg q.x3
    have b0 := int_sq_le_four (a := 2 * q.x0 + q.x3) (by omega)
    have b1 := int_sq_le_four (a := 2 * q.x1 + q.x3) (by omega)
    have b2 := int_sq_le_four (a := 2 * q.x2 + q.x3) (by omega)
    have b3 := int_sq_le_four (a := q.x3) (by omega)
    have hx3 : q.x3 = -2 ∨ q.x3 = -1 ∨ q.x3 = 0 ∨ q.x3 = 1 ∨ q.x3 = 2 := by omega
    cases q with | mk x0 x1 x2 x3 =>
    simp only [nrd] at hn
    simp only at h4 s0 s1 s2 s3 b0 b1 b2 b3 hx3
    rcases hx3 with rfl | rfl | rfl | rfl | rfl
    · have e0 : 2 * x0 + -2 = 0 := int_sq_eq_zero (by omega)
      have e1 : 2 * x1 + -2 = 0 := int_sq_eq_zero (by omega)
      have e2 : 2 * x2 + -2 = 0 := int_sq_eq_zero (by omega)
      have h0 : x0 = 1 := by omega
      have h1 : x1 = 1 := by omega
      have h2 : x2 = 1 := by omega
      subst h0; subst h1; subst h2
      simp [hurwitzUnits]
    · have h0 : x0 = 0 ∨ x0 = 1 := by omega
      have h1 : x1 = 0 ∨ x1 = 1 := by omega
      have h2 : x2 = 0 ∨ x2 = 1 := by omega
      rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp [hurwitzUnits]
    · have h0 : x0 = -1 ∨ x0 = 0 ∨ x0 = 1 := by omega
      have h1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1 := by omega
      have h2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1 := by omega
      rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      first | omega | simp [hurwitzUnits]
    · have h0 : x0 = -1 ∨ x0 = 0 := by omega
      have h1 : x1 = -1 ∨ x1 = 0 := by omega
      have h2 : x2 = -1 ∨ x2 = 0 := by omega
      rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp [hurwitzUnits]
    · have e0 : 2 * x0 + 2 = 0 := int_sq_eq_zero (by omega)
      have e1 : 2 * x1 + 2 = 0 := int_sq_eq_zero (by omega)
      have e2 : 2 * x2 + 2 = 0 := int_sq_eq_zero (by omega)
      have h0 : x0 = -1 := by omega
      have h1 : x1 = -1 := by omega
      have h2 : x2 = -1 := by omega
      subst h0; subst h1; subst h2
      simp [hurwitzUnits]
  · intro hmem
    simp only [hurwitzUnits, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem hurwitzUnits_nodup : hurwitzUnits.Nodup := by
  simp only [hurwitzUnits, List.nodup_cons, List.nodup_nil, List.mem_cons,
    List.not_mem_nil, or_false, not_or, Hurwitz.mk.injEq, and_true]
  grind

private theorem nrd_even_iff_mul_pi (q : Hurwitz) :
    nrd q % 2 = 0 ↔ ∃ q' : Hurwitz, q = hmul q' hPi := by
  constructor
  · intro hev
    have hmod : q.x3 % 2 = 0 ∧ (q.x0 + q.x1 + q.x2) % 2 = 0 := by
      have e0 : q.x0 = 2 * (q.x0 / 2) + q.x0 % 2 := by omega
      have e1 : q.x1 = 2 * (q.x1 / 2) + q.x1 % 2 := by omega
      have e2 : q.x2 = 2 * (q.x2 / 2) + q.x2 % 2 := by omega
      have e3 : q.x3 = 2 * (q.x3 / 2) + q.x3 % 2 := by omega
      have hdiff : nrd q - ((q.x0 % 2) * (q.x0 % 2) + (q.x1 % 2) * (q.x1 % 2) +
          (q.x2 % 2) * (q.x2 % 2) + (q.x3 % 2) * (q.x3 % 2) +
          (q.x0 % 2 + q.x1 % 2 + q.x2 % 2) * (q.x3 % 2)) =
          2 * ((q.x0 / 2) * (2 * (q.x0 / 2) + 2 * (q.x0 % 2) + q.x3) +
               (q.x1 / 2) * (2 * (q.x1 / 2) + 2 * (q.x1 % 2) + q.x3) +
               (q.x2 / 2) * (2 * (q.x2 / 2) + 2 * (q.x2 % 2) + q.x3) +
               (q.x3 / 2) * (2 * (q.x3 / 2) + 2 * (q.x3 % 2) + q.x0 % 2 + q.x1 % 2 + q.x2 % 2)) := by
        simp only [nrd]; grind
      have hmod2 : ((q.x0 % 2) * (q.x0 % 2) + (q.x1 % 2) * (q.x1 % 2) +
          (q.x2 % 2) * (q.x2 % 2) + (q.x3 % 2) * (q.x3 % 2) +
          (q.x0 % 2 + q.x1 % 2 + q.x2 % 2) * (q.x3 % 2)) % 2 = 0 := by omega
      have h0 : q.x0 % 2 = 0 ∨ q.x0 % 2 = 1 := by omega
      have h1 : q.x1 % 2 = 0 ∨ q.x1 % 2 = 1 := by omega
      have h2 : q.x2 % 2 = 0 ∨ q.x2 % 2 = 1 := by omega
      have h3 : q.x3 % 2 = 0 ∨ q.x3 % 2 = 1 := by omega
      clear e0 e1 e2 e3 hdiff hev
      rcases h0 with r0 | r0 <;> rcases h1 with r1 | r1 <;>
      rcases h2 with r2 | r2 <;> rcases h3 with r3 | r3 <;>
      (try rw [r0, r1, r2, r3] at hmod2; omega)
    refine ⟨⟨(q.x0 + q.x1 - q.x2) / 2, (-q.x0 + q.x1 - q.x2 - q.x3) / 2,
      -q.x3 / 2, q.x2 + q.x3⟩, ?_⟩
    apply hurwitz_ext <;> simp only [hmul, hPi] <;> omega
  · rintro ⟨q', rfl⟩
    rw [nrd_hmul]
    have hpi : nrd hPi = 2 := rfl
    rw [hpi]
    omega

private theorem div3_factor (q r : Hurwitz) (hn : nrd q = 3) (hr : nrd r = 3)
    (d0 : (hmul q (hconj r)).x0 % 3 = 0)
    (d1 : (hmul q (hconj r)).x1 % 3 = 0)
    (d2 : (hmul q (hconj r)).x2 % 3 = 0)
    (d3 : (hmul q (hconj r)).x3 % 3 = 0) :
    ∃ u : Hurwitz, u ∈ hurwitzUnits ∧ q = hmul u r := by
  let p := hmul q (hconj r)
  let u : Hurwitz := ⟨p.x0 / 3, p.x1 / 3, p.x2 / 3, p.x3 / 3⟩
  have h3u : hmul u ⟨3, 0, 0, 0⟩ = p := by
    rw [hmul_scalar_right]
    apply hurwitz_ext <;> simp only [u, p] <;> omega
  have hmul_ur : hmul (hmul u r) ⟨3, 0, 0, 0⟩ = hmul q ⟨3, 0, 0, 0⟩ := by
    have hc : hmul (hconj r) r = ⟨3, 0, 0, 0⟩ := by
      rw [(hmul_conj r).2, hr]
    have hcomm : hmul r ⟨3, 0, 0, 0⟩ = hmul ⟨3, 0, 0, 0⟩ r := by
      apply hurwitz_ext <;> simp only [hmul] <;> grind
    calc hmul (hmul u r) ⟨3, 0, 0, 0⟩
        = hmul u (hmul r ⟨3, 0, 0, 0⟩) := hmul_assoc u r ⟨3, 0, 0, 0⟩
      _ = hmul u (hmul ⟨3, 0, 0, 0⟩ r) := by rw [hcomm]
      _ = hmul (hmul u ⟨3, 0, 0, 0⟩) r := (hmul_assoc u ⟨3, 0, 0, 0⟩ r).symm
      _ = hmul p r := by rw [h3u]
      _ = hmul q (hmul (hconj r) r) := hmul_assoc q (hconj r) r
      _ = hmul q ⟨3, 0, 0, 0⟩ := by rw [hc]
  have h3pos : 0 < nrd ⟨3, 0, 0, 0⟩ := by show (0 : Int) < 9; omega
  have hq : q = hmul u r :=
    (hmul_right_cancel ⟨3, 0, 0, 0⟩ (hmul u r) q h3pos hmul_ur).symm
  have hnu : nrd u = 1 := by
    have := nrd_hmul u r
    rw [← hq, hn, hr] at this
    omega
  exact ⟨u, (mem_hurwitzUnits_iff u).mp hnu, hq⟩

private theorem div3_mod_table (r0 r1 r2 r3 : Int)
    (h0 : r0 = 0 ∨ r0 = 1 ∨ r0 = 2) (h1 : r1 = 0 ∨ r1 = 1 ∨ r1 = 2)
    (h2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 2) (h3 : r3 = 0 ∨ r3 = 1 ∨ r3 = 2)
    (hn : (r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 + (r0 + r1 + r2) * r3) % 3 = 0)
    (hnotall : ¬ (r0 = 0 ∧ r1 = 0 ∧ r2 = 0 ∧ r3 = 0)) :
    ((r0 + 2 * r1 + r3) % 3 = 0 ∧ (-r0 + 2 * r1 - r2) % 3 = 0 ∧
      (-r0 + r1 - r3) % 3 = 0 ∧ (-2 * r1 + 2 * r2 + r3) % 3 = 0) ∨
    ((r0 - 2 * r2 - r3) % 3 = 0 ∧ (-r0 - r2 - 2 * r3) % 3 = 0 ∧
      (r0 - r1 - r3) % 3 = 0 ∧ (2 * r1 + 2 * r2 + 3 * r3) % 3 = 0) ∨
    ((r0 + 2 * r2 + r3) % 3 = 0 ∧ (r0 + 2 * r1 + r2 + 2 * r3) % 3 = 0 ∧
      (-r0 + r1 + 2 * r2 + r3) % 3 = 0 ∧ (-2 * r1 - 2 * r2 - r3) % 3 = 0) ∨
    ((r0 - 2 * r1 - r3) % 3 = 0 ∧ (r0 + r2) % 3 = 0 ∧
      (r0 - r1 + 2 * r2 + r3) % 3 = 0 ∧ (2 * r1 - 2 * r2 + r3) % 3 = 0) := by
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
  first
    | exact absurd ⟨rfl, rfl, rfl, rfl⟩ hnotall
    | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
    | cases hn

private theorem div3_exists_rep (x0 x1 x2 x3 : Int)
    (hn3 : (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + (x0 + x1 + x2) * x3) % 3 = 0)
    (hnotall : ¬ (x0 % 3 = 0 ∧ x1 % 3 = 0 ∧ x2 % 3 = 0 ∧ x3 % 3 = 0)) :
    ((x0 + 2 * x1 + x3) % 3 = 0 ∧ (-x0 + 2 * x1 - x2) % 3 = 0 ∧
      (-x0 + x1 - x3) % 3 = 0 ∧ (-2 * x1 + 2 * x2 + x3) % 3 = 0) ∨
    ((x0 - 2 * x2 - x3) % 3 = 0 ∧ (-x0 - x2 - 2 * x3) % 3 = 0 ∧
      (x0 - x1 - x3) % 3 = 0 ∧ (2 * x1 + 2 * x2 + 3 * x3) % 3 = 0) ∨
    ((x0 + 2 * x2 + x3) % 3 = 0 ∧ (x0 + 2 * x1 + x2 + 2 * x3) % 3 = 0 ∧
      (-x0 + x1 + 2 * x2 + x3) % 3 = 0 ∧ (-2 * x1 - 2 * x2 - x3) % 3 = 0) ∨
    ((x0 - 2 * x1 - x3) % 3 = 0 ∧ (x0 + x2) % 3 = 0 ∧
      (x0 - x1 + 2 * x2 + x3) % 3 = 0 ∧ (2 * x1 - 2 * x2 + x3) % 3 = 0) := by
  have e0 : x0 = 3 * (x0 / 3) + x0 % 3 := by omega
  have e1 : x1 = 3 * (x1 / 3) + x1 % 3 := by omega
  have e2 : x2 = 3 * (x2 / 3) + x2 % 3 := by omega
  have e3 : x3 = 3 * (x3 / 3) + x3 % 3 := by omega
  have hmod_nrd :
      ((x0 % 3) * (x0 % 3) + (x1 % 3) * (x1 % 3) + (x2 % 3) * (x2 % 3) + (x3 % 3) * (x3 % 3) +
        (x0 % 3 + x1 % 3 + x2 % 3) * (x3 % 3)) % 3 = 0 := by
    have hdiff : (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + (x0 + x1 + x2) * x3) -
        ((x0 % 3) * (x0 % 3) + (x1 % 3) * (x1 % 3) + (x2 % 3) * (x2 % 3) + (x3 % 3) * (x3 % 3) +
          (x0 % 3 + x1 % 3 + x2 % 3) * (x3 % 3)) =
        3 * ((x0 / 3) * (3 * (x0 / 3) + 2 * (x0 % 3) + x3) +
             (x1 / 3) * (3 * (x1 / 3) + 2 * (x1 % 3) + x3) +
             (x2 / 3) * (3 * (x2 / 3) + 2 * (x2 % 3) + x3) +
             (x3 / 3) * (3 * (x3 / 3) + 2 * (x3 % 3) + x0 % 3 + x1 % 3 + x2 % 3)) := by grind
    omega
  rcases div3_mod_table (x0 % 3) (x1 % 3) (x2 % 3) (x3 % 3)
      (by omega) (by omega) (by omega) (by omega) hmod_nrd hnotall with
    ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))

private theorem norm3_decomp (q : Hurwitz) :
    nrd q = 3 ↔ ∃ u, u ∈ hurwitzUnits ∧ ∃ r, r ∈ norm3Reps ∧ q = hmul u r := by
  constructor
  · intro hn
    have hnotall : ¬ (q.x0 % 3 = 0 ∧ q.x1 % 3 = 0 ∧ q.x2 % 3 = 0 ∧ q.x3 % 3 = 0) := by
      intro ⟨z0, z1, z2, z3⟩
      have hn' : nrd q = q.x0 * q.x0 + q.x1 * q.x1 + q.x2 * q.x2 + q.x3 * q.x3 +
          (q.x0 + q.x1 + q.x2) * q.x3 := rfl
      have e0 : q.x0 = 3 * (q.x0 / 3) := by omega
      have e1 : q.x1 = 3 * (q.x1 / 3) := by omega
      have e2 : q.x2 = 3 * (q.x2 / 3) := by omega
      have e3 : q.x3 = 3 * (q.x3 / 3) := by omega
      have h9 : nrd q = 9 * ((q.x0 / 3) * (q.x0 / 3) + (q.x1 / 3) * (q.x1 / 3) +
          (q.x2 / 3) * (q.x2 / 3) + (q.x3 / 3) * (q.x3 / 3) +
          (q.x0 / 3 + q.x1 / 3 + q.x2 / 3) * (q.x3 / 3)) := by grind
      omega
    have hn3 : (q.x0 * q.x0 + q.x1 * q.x1 + q.x2 * q.x2 + q.x3 * q.x3 +
        (q.x0 + q.x1 + q.x2) * q.x3) % 3 = 0 := by
      have : nrd q = 3 := hn
      simp only [nrd] at this
      omega
    rcases div3_exists_rep q.x0 q.x1 q.x2 q.x3 hn3 hnotall with
      ⟨d0, d1, d2, d3⟩ | ⟨d0, d1, d2, d3⟩ | ⟨d0, d1, d2, d3⟩ | ⟨d0, d1, d2, d3⟩
    · have ⟨u, hu, hq⟩ := div3_factor q ⟨1, 1, 1, 0⟩ hn rfl
        (by simp only [hmul, hconj]; omega) (by simp only [hmul, hconj]; omega)
        (by simp only [hmul, hconj]; omega) (by simp only [hmul, hconj]; omega)
      exact ⟨u, hu, ⟨1, 1, 1, 0⟩, by simp [norm3Reps], hq⟩
    · have ⟨u, hu, hq⟩ := div3_factor q ⟨1, 1, -1, 0⟩ hn rfl
        (by simp only [hmul, hconj]; omega) (by simp only [hmul, hconj]; omega)
        (by simp only [hmul, hconj]; omega) (by simp only [hmul, hconj]; omega)
      exact ⟨u, hu, ⟨1, 1, -1, 0⟩, by simp [norm3Reps], hq⟩
    · have ⟨u, hu, hq⟩ := div3_factor q ⟨1, -1, 1, 0⟩ hn rfl
        (by simp only [hmul, hconj]; omega) (by simp only [hmul, hconj]; omega)
        (by simp only [hmul, hconj]; omega) (by simp only [hmul, hconj]; omega)
      exact ⟨u, hu, ⟨1, -1, 1, 0⟩, by simp [norm3Reps], hq⟩
    · have ⟨u, hu, hq⟩ := div3_factor q ⟨1, -1, -1, 0⟩ hn rfl
        (by simp only [hmul, hconj]; omega) (by simp only [hmul, hconj]; omega)
        (by simp only [hmul, hconj]; omega) (by simp only [hmul, hconj]; omega)
      exact ⟨u, hu, ⟨1, -1, -1, 0⟩, by simp [norm3Reps], hq⟩
  · rintro ⟨u, hu, r, hr, rfl⟩
    rw [nrd_hmul, (mem_hurwitzUnits_iff u).mpr hu]
    simp only [norm3Reps, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl

private theorem norm3_unique (u₁ u₂ r₁ r₂ : Hurwitz)
    (hu₁ : u₁ ∈ hurwitzUnits) (_hu₂ : u₂ ∈ hurwitzUnits)
    (hr₁ : r₁ ∈ norm3Reps) (hr₂ : r₂ ∈ norm3Reps)
    (heq : hmul u₁ r₁ = hmul u₂ r₂) : u₁ = u₂ ∧ r₁ = r₂ := by
  have hn1 : nrd u₁ = 1 := (mem_hurwitzUnits_iff u₁).mpr hu₁
  have hr1_nrd : nrd r₁ = 3 := by
    simp only [norm3Reps, List.mem_cons, List.not_mem_nil, or_false] at hr₁
    rcases hr₁ with rfl | rfl | rfl | rfl <;> rfl
  have hr2_nrd : nrd r₂ = 3 := by
    simp only [norm3Reps, List.mem_cons, List.not_mem_nil, or_false] at hr₂
    rcases hr₂ with rfl | rfl | rfl | rfl <;> rfl
  have hr_eq : r₁ = r₂ := by
    have h3 : hmul r₁ (hconj r₂) = hmul (hmul (hconj u₁) u₂) ⟨3, 0, 0, 0⟩ := by
      have hL : hmul (hconj u₁) (hmul u₁ r₁) = r₁ := by
        rw [← hmul_assoc, (hmul_conj u₁).2, hn1]
        exact (hmul_one r₁).1
      have hR : hmul (hmul u₂ r₂) (hconj r₂) = hmul u₂ ⟨3, 0, 0, 0⟩ := by
        rw [hmul_assoc, (hmul_conj r₂).1, hr2_nrd]
      calc hmul r₁ (hconj r₂)
          = hmul (hmul (hconj u₁) (hmul u₁ r₁)) (hconj r₂) := by rw [hL]
        _ = hmul (hmul (hconj u₁) (hmul u₂ r₂)) (hconj r₂) := by rw [heq]
        _ = hmul (hconj u₁) (hmul (hmul u₂ r₂) (hconj r₂)) := hmul_assoc _ _ _
        _ = hmul (hconj u₁) (hmul u₂ ⟨3, 0, 0, 0⟩) := by rw [hR]
        _ = hmul (hmul (hconj u₁) u₂) ⟨3, 0, 0, 0⟩ := (hmul_assoc _ _ _).symm
    rw [hmul_scalar_right] at h3
    have hd0 : (hmul r₁ (hconj r₂)).x0 % 3 = 0 := by rw [h3]; simp only; omega
    have hd1 : (hmul r₁ (hconj r₂)).x1 % 3 = 0 := by rw [h3]; simp only; omega
    have hd2 : (hmul r₁ (hconj r₂)).x2 % 3 = 0 := by rw [h3]; simp only; omega
    have hd3 : (hmul r₁ (hconj r₂)).x3 % 3 = 0 := by rw [h3]; simp only; omega
    simp only [norm3Reps, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
    rcases hr₁ with rfl | rfl | rfl | rfl <;>
    rcases hr₂ with rfl | rfl | rfl | rfl <;>
    first | rfl | (simp only [hmul, hconj] at hd0 hd1 hd2 hd3; omega)
  subst hr_eq
  exact ⟨hmul_right_cancel r₁ u₁ u₂ (by omega) heq, rfl⟩

private theorem sumDivsAux_congr (n : Nat) (f g : Nat → Nat) (k : Nat)
    (h : ∀ d, 1 ≤ d → d ≤ k → n % d = 0 → f d = g d) :
    sumDivsAux n f k = sumDivsAux n g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumDivsAux]
    rw [ih (fun d hd1 hdk hd => h d hd1 (Nat.le_succ_of_le hdk) hd)]
    by_cases hd : n % (k + 1) = 0
    · simp only [hd, ↓reduceIte, h (k + 1) (Nat.succ_pos k) (Nat.le_refl _) hd]
    · simp only [hd, ↓reduceIte]

private theorem sumDivsAux_zero (n : Nat) (f : Nat → Nat) (k : Nat)
    (h : ∀ d, 1 ≤ d → d ≤ k → n % d = 0 → f d = 0) :
    sumDivsAux n f k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumDivsAux]
    rw [ih (fun d hd1 hdk hd => h d hd1 (Nat.le_succ_of_le hdk) hd)]
    by_cases hd : n % (k + 1) = 0
    · simp only [hd, ↓reduceIte, h (k + 1) (Nat.succ_pos k) (Nat.le_refl _) hd]
    · simp only [hd, ↓reduceIte]

private theorem sumDivsAux_single (n : Nat) (f : Nat → Nat) (a₀ k : Nat)
    (ha0 : 1 ≤ a₀) (hle : a₀ ≤ k) (hdvd : n % a₀ = 0)
    (hzero : ∀ d, 1 ≤ d → d ≤ k → n % d = 0 → d ≠ a₀ → f d = 0) :
    sumDivsAux n f k = f a₀ := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sumDivsAux]
    by_cases heq : k + 1 = a₀
    · rw [heq, hdvd]
      simp only [↓reduceIte]
      have hz : sumDivsAux n f k = 0 := by
        apply sumDivsAux_zero
        intro d hd1 hdk hd
        exact hzero d hd1 (Nat.le_succ_of_le hdk) hd (by omega)
      rw [hz, Nat.zero_add]
    · have ha0_le : a₀ ≤ k := by omega
      rw [ih ha0_le (fun d hd1 hdk hd hne => hzero d hd1 (Nat.le_succ_of_le hdk) hd hne)]
      by_cases hd : n % (k + 1) = 0
      · simp only [hd, ↓reduceIte, hzero (k + 1) (Nat.succ_pos k) (Nat.le_refl _) hd heq, Nat.add_zero]
      · simp only [hd, ↓reduceIte, Nat.add_zero]

private theorem sumDivsAux_add (n : Nat) (f g : Nat → Nat) (k : Nat) :
    sumDivsAux n (fun d => f d + g d) k = sumDivsAux n f k + sumDivsAux n g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumDivsAux, ih]
    split <;> omega

private theorem sumDivsAux_mul_left (n c : Nat) (f : Nat → Nat) (k : Nat) :
    sumDivsAux n (fun d => c * f d) k = c * sumDivsAux n f k := by
  induction k with
  | zero => simp [sumDivsAux]
  | succ k ih =>
    simp only [sumDivsAux, ih]
    split
    · rw [Nat.mul_add]
    · simp only [Nat.add_zero]

private theorem sumDivsAux_mul_right (n c : Nat) (f : Nat → Nat) (k : Nat) :
    sumDivsAux n (fun d => f d * c) k = sumDivsAux n f k * c := by
  induction k with
  | zero => simp [sumDivsAux]
  | succ k ih =>
    simp only [sumDivsAux, ih]
    split
    · rw [Nat.add_mul]
    · simp only [Nat.add_zero]

private theorem sumDivsAux_eq_of_gt (n : Nat) (f : Nat → Nat) (k : Nat) (hn : 1 ≤ n) (hk : n ≤ k) :
    sumDivsAux n f k = sumDivsAux n f n := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hnk : n ≤ k
    · simp only [sumDivsAux]
      have hne : n % (k + 1) ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hne, ↓reduceIte, Nat.add_zero]
      exact ih hnk
    · have : k + 1 = n := by omega
      rw [this]

private theorem sumDivsAux_two_mul_odd (m k : Nat) :
    sumDivsAux (2 * m) (fun d => if d % 2 = 1 then d else 0) k =
      sumDivsAux m (fun d => if d % 2 = 1 then d else 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumDivsAux, ih]
    by_cases hodd : (k + 1) % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hiff : (2 * m) % (k + 1) = 0 ↔ m % (k + 1) = 0 := by
        constructor
        · intro h
          have hdvd : (k + 1) ∣ 2 * m := Nat.dvd_of_mod_eq_zero h
          have hcop : Nat.Coprime (k + 1) 2 := by
            show Nat.gcd (k + 1) 2 = 1
            rw [Nat.gcd_comm, Nat.gcd_rec]
            have : (k + 1) % 2 = 1 := hodd
            rw [this]
            rfl
          exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hdvd)
        · intro h
          have hdvd : (k + 1) ∣ m := Nat.dvd_of_mod_eq_zero h
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_mul_left m 2))
      by_cases hm : m % (k + 1) = 0
      · have h2m : (2 * m) % (k + 1) = 0 := hiff.mpr hm
        simp only [hm, h2m, ↓reduceIte]
      · have h2m : ¬ (2 * m) % (k + 1) = 0 := fun h => hm (hiff.mp h)
        simp only [hm, h2m, ↓reduceIte]
    · simp only [hodd, ↓reduceIte]
      split <;> split <;> omega

private theorem sigma1Odd_two_mul (m : Nat) (hm : 1 ≤ m) :
    sigma1Odd (2 * m) = sigma1Odd m := by
  unfold sigma1Odd sumDivs
  rw [sumDivsAux_two_mul_odd m (2 * m)]
  exact sumDivsAux_eq_of_gt m _ (2 * m) hm (by omega)

private theorem sigma1Odd_of_odd (n : Nat) (hodd : n % 2 = 1) :
    sigma1Odd n = sigma1 n := by
  unfold sigma1Odd sigma1 sumDivs
  apply sumDivsAux_congr
  intro d _ _ hd
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hd
  rcases hdvd with ⟨q, hq⟩
  have hd_odd : d % 2 = 1 := by
    have h2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases h2 with hev | h1
    · have h2d : d = 2 * (d / 2) := by omega
      have : n = 2 * (d / 2 * q) := by
        calc n = d * q := hq
          _ = 2 * (d / 2) * q := by rw [← h2d]
          _ = 2 * (d / 2 * q) := Nat.mul_assoc _ _ _
      omega
    · exact h1
  simp only [hd_odd, ↓reduceIte]

private theorem sumDivsAux_even_part (m k : Nat) :
    sumDivsAux (2 * m) (fun d => if d % 2 = 0 then d else 0) (2 * k) =
      2 * sumDivsAux m (fun d => d) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2]
    simp only [sumDivsAux]
    have hodd_step : ¬ (2 * k + 1) % 2 = 0 := by omega
    have heven_step : (2 * k + 1 + 1) % 2 = 0 := by omega
    simp only [hodd_step, heven_step, ↓reduceIte]
    have hiff : (2 * m) % (2 * k + 1 + 1) = 0 ↔ m % (k + 1) = 0 := by
      have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [heq]
      constructor
      · intro h
        rcases Nat.dvd_of_mod_eq_zero h with ⟨q, hq⟩
        have : m = (k + 1) * q := by
          have : 2 * m = 2 * ((k + 1) * q) := by rw [hq, Nat.mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        exact Nat.mod_eq_zero_of_dvd ⟨q, this⟩
      · intro h
        rcases Nat.dvd_of_mod_eq_zero h with ⟨q, hq⟩
        have : 2 * m = 2 * (k + 1) * q := by rw [hq, Nat.mul_assoc]
        exact Nat.mod_eq_zero_of_dvd ⟨q, this⟩
    rw [ih]
    by_cases hm : m % (k + 1) = 0
    · have h2m : (2 * m) % (2 * k + 1 + 1) = 0 := hiff.mpr hm
      simp only [hm, h2m, ↓reduceIte]
      split <;> omega
    · have h2m : ¬ (2 * m) % (2 * k + 1 + 1) = 0 := fun h => hm (hiff.mp h)
      simp only [hm, h2m, ↓reduceIte]
      split <;> omega

private theorem sigma1Odd_dirichlet_two (m : Nat) (_hm : 1 ≤ m) :
    sigma1Odd (2 * m) + 2 * sigma1 m = sigma1 (2 * m) := by
  unfold sigma1Odd sigma1 sumDivs
  rw [← sumDivsAux_even_part m m, ← sumDivsAux_add]
  apply sumDivsAux_congr
  intro d _ _ _
  split <;> split <;> omega

private theorem sigma1Odd_pow_two : ∀ k : Nat, sigma1Odd (2 ^ k) = 1
  | 0 => rfl
  | k + 1 => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [hpow, sigma1Odd_two_mul (2 ^ k) hpos, sigma1Odd_pow_two k]

private theorem odd_mul_indicator (a b : Nat) :
    (if (a * b) % 2 = 1 then a * b else 0) =
      (if a % 2 = 1 then a else 0) * (if b % 2 = 1 then b else 0) := by
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1
  · have hab : (a * b) % 2 = 1 := by rw [Nat.mul_mod, ha, hb]
    simp only [ha, hb, hab, ↓reduceIte]
  · have hab : ¬ (a * b) % 2 = 1 := by
      have hb0 : b % 2 = 0 := by omega
      rw [Nat.mul_mod, hb0]
      omega
    simp only [ha, hb, hab, ↓reduceIte, Nat.mul_zero]
  · have hab : ¬ (a * b) % 2 = 1 := by
      have ha0 : a % 2 = 0 := by omega
      rw [Nat.mul_mod, ha0]
      omega
    simp only [ha, hb, hab, ↓reduceIte, Nat.zero_mul]
  · have hab : ¬ (a * b) % 2 = 1 := by
      have ha0 : a % 2 = 0 := by omega
      rw [Nat.mul_mod, ha0]
      omega
    simp only [ha, hb, hab, ↓reduceIte, Nat.zero_mul]

private theorem coprime_dvd_factor {m n d : Nat} (hcop : Nat.gcd m n = 1) (hd : d ∣ m * n) :
    Nat.gcd d m * Nat.gcd d n = d := by
  have h1 : Nat.gcd d m ∣ d := Nat.gcd_dvd_left d m
  have h2 : Nat.gcd d n ∣ d := Nat.gcd_dvd_left d n
  have hcop_g : Nat.Coprime (Nat.gcd d m) (Nat.gcd d n) := by
    have hm : Nat.gcd d m ∣ m := Nat.gcd_dvd_right d m
    have hn : Nat.gcd d n ∣ n := Nat.gcd_dvd_right d n
    exact Nat.Coprime.coprime_dvd_left hm (Nat.Coprime.coprime_dvd_right hn hcop)
  have hl : Nat.gcd d m * Nat.gcd d n ∣ d := hcop_g.mul_dvd_of_dvd_of_dvd h1 h2
  have hr : d ∣ Nat.gcd d m * Nat.gcd d n := by
    have hgm : d ∣ Nat.gcd d m * n := by
      have : Nat.gcd d m * n = Nat.gcd (d * n) (m * n) := (Nat.gcd_mul_right d n m).symm
      rw [this]
      exact Nat.dvd_gcd (Nat.dvd_mul_right d n) hd
    have hgn : d ∣ Nat.gcd d m * Nat.gcd d n := by
      have : Nat.gcd d m * Nat.gcd d n = Nat.gcd (Nat.gcd d m * d) (Nat.gcd d m * n) :=
        (Nat.gcd_mul_left (Nat.gcd d m) d n).symm
      rw [this]
      exact Nat.dvd_gcd (Nat.dvd_mul_left d (Nat.gcd d m)) hgm
    exact hgn
  exact Nat.dvd_antisymm hl hr

private theorem coprime_factor_unique {m n a b : Nat} (hcop : Nat.gcd m n = 1)
    (ha : a ∣ m) (hb : b ∣ n) :
    Nat.gcd (a * b) m = a ∧ Nat.gcd (a * b) n = b := by
  have hbm : Nat.Coprime b m := Nat.Coprime.coprime_dvd_left hb (Nat.Coprime.symm hcop)
  have han : Nat.Coprime a n := Nat.Coprime.coprime_dvd_left ha hcop
  constructor
  · rw [Nat.Coprime.gcd_mul_right_cancel a hbm, Nat.gcd_eq_left ha]
  · rw [Nat.Coprime.gcd_mul_left_cancel b han, Nat.gcd_eq_left hb]

private theorem sumDivsAux_coprime_mul (m n : Nat) (f : Nat → Nat)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.gcd m n = 1) (k : Nat) :
    sumDivsAux (m * n) f k =
      sumDivsAux m (fun a => sumDivsAux n (fun b => if a * b ≤ k then f (a * b) else 0) n) m := by
  induction k with
  | zero =>
    symm
    apply sumDivsAux_zero
    intro a ha _ _
    apply sumDivsAux_zero
    intro b hb _ _
    have : ¬ a * b ≤ 0 := by
      have : 1 ≤ a * b := Nat.mul_pos ha hb
      omega
    simp only [this, ↓reduceIte]
  | succ k ih =>
    simp only [sumDivsAux, ih]
    have hsplit :
        sumDivsAux m (fun a => sumDivsAux n (fun b => if a * b ≤ k + 1 then f (a * b) else 0) n) m =
        sumDivsAux m (fun a => sumDivsAux n (fun b => if a * b ≤ k then f (a * b) else 0) n) m +
        sumDivsAux m (fun a => sumDivsAux n (fun b => if a * b = k + 1 then f (a * b) else 0) n) m := by
      rw [← sumDivsAux_add]
      apply sumDivsAux_congr
      intro a _ _ _
      rw [← sumDivsAux_add]
      apply sumDivsAux_congr
      intro b _ _ _
      split <;> split <;> split <;> omega
    rw [hsplit]
    congr 1
    by_cases hd : (m * n) % (k + 1) = 0
    · simp only [hd, ↓reduceIte]
      have hdvd : (k + 1) ∣ m * n := Nat.dvd_of_mod_eq_zero hd
      let a₀ := Nat.gcd (k + 1) m
      let b₀ := Nat.gcd (k + 1) n
      have hmul_ab : a₀ * b₀ = k + 1 := coprime_dvd_factor hcop hdvd
      have ha0_dvd : a₀ ∣ m := Nat.gcd_dvd_right (k + 1) m
      have hb0_dvd : b₀ ∣ n := Nat.gcd_dvd_right (k + 1) n
      have ha0_pos : 1 ≤ a₀ := Nat.gcd_pos_of_pos_left m (Nat.succ_pos k)
      have hb0_pos : 1 ≤ b₀ := Nat.gcd_pos_of_pos_left n (Nat.succ_pos k)
      have ha0_le : a₀ ≤ m := Nat.le_of_dvd hm ha0_dvd
      have hb0_le : b₀ ≤ n := Nat.le_of_dvd hn hb0_dvd
      symm
      rw [sumDivsAux_single m _ a₀ m ha0_pos ha0_le (Nat.mod_eq_zero_of_dvd ha0_dvd)]
      · rw [sumDivsAux_single n _ b₀ n hb0_pos hb0_le (Nat.mod_eq_zero_of_dvd hb0_dvd)]
        · simp only [hmul_ab, ↓reduceIte]
        · intro b _ _ hb_mod hne
          have hneq : a₀ * b ≠ k + 1 := by
            intro heq
            have huniq := (coprime_factor_unique hcop ha0_dvd (Nat.dvd_of_mod_eq_zero hb_mod)).2
            rw [heq] at huniq
            exact hne huniq.symm
          simp only [hneq, ↓reduceIte]
      · intro a _ _ ha_mod hne
        apply sumDivsAux_zero
        intro b _ _ hb_mod
        have hneq : a * b ≠ k + 1 := by
          intro heq
          have huniq := (coprime_factor_unique hcop (Nat.dvd_of_mod_eq_zero ha_mod)
            (Nat.dvd_of_mod_eq_zero hb_mod)).1
          rw [heq] at huniq
          exact hne huniq.symm
        simp only [hneq, ↓reduceIte]
    · simp only [hd, ↓reduceIte]
      symm
      apply sumDivsAux_zero
      intro a _ _ ha_mod
      apply sumDivsAux_zero
      intro b _ _ hb_mod
      have hneq : a * b ≠ k + 1 := by
        intro heq
        have hab_dvd : a * b ∣ m * n :=
          Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero ha_mod) (Nat.dvd_of_mod_eq_zero hb_mod)
        rw [heq] at hab_dvd
        exact hd (Nat.mod_eq_zero_of_dvd hab_dvd)
      simp only [hneq, ↓reduceIte]

private theorem sigma1Odd_mul_coprime (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.gcd m n = 1) :
    sigma1Odd (m * n) = sigma1Odd m * sigma1Odd n := by
  unfold sigma1Odd sumDivs
  rw [sumDivsAux_coprime_mul m n _ hm hn hcop (m * n)]
  have h1 : sumDivsAux m
      (fun a => sumDivsAux n (fun b => if a * b ≤ m * n then
        (if (a * b) % 2 = 1 then a * b else 0) else 0) n) m =
      sumDivsAux m (fun a => (if a % 2 = 1 then a else 0) *
        sumDivsAux n (fun b => if b % 2 = 1 then b else 0) n) m := by
    apply sumDivsAux_congr
    intro a _ ham _
    rw [← sumDivsAux_mul_left]
    apply sumDivsAux_congr
    intro b _ hbn _
    have hle : a * b ≤ m * n := Nat.mul_le_mul ham hbn
    simp only [hle, ↓reduceIte]
    exact odd_mul_indicator a b
  rw [h1, sumDivsAux_mul_right]

theorem solution_main : type_of% @OMA.S_mo_423536.main :=
  ⟨hmul_assoc, hmul_one, hmul_conj, nrd_hmul, nrd_nonneg_and_zero, hmul_right_cancel,
    ⟨rfl, hurwitzUnits_nodup, mem_hurwitzUnits_iff⟩,
    ⟨rfl, nrd_even_iff_mul_pi⟩,
    ⟨rfl, norm3_decomp, norm3_unique⟩,
    sigma1Odd_two_mul, sigma1Odd_of_odd, sigma1Odd_dirichlet_two,
    sigma1Odd_pow_two, sigma1Odd_mul_coprime⟩

end OMA.P_mo_423536

theorem OMA.solution : type_of% @OMA.S_mo_423536.main := OMA.P_mo_423536.solution_main
