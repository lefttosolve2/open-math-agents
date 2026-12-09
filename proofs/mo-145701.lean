import OMAStatements.S_mo_145701

open OMA.S_mo_145701

namespace Aux145701

/-- elements of Z[sqrt d] whose sqrt d-coordinate is divisible by b -/
def Sb (d b : ℤ) : Subring (Zsqrtd d) where
  carrier := {z | b ∣ z.im}
  mul_mem' := by
    intro z w hz hw
    simp only [Set.mem_ofPred_eq, Zsqrtd.im_mul] at *
    exact dvd_add (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_left hz _)
  one_mem' := by simp
  add_mem' := by
    intro z w hz hw
    simp only [Set.mem_ofPred_eq, Zsqrtd.im_add] at *
    exact dvd_add hz hw
  zero_mem' := by simp
  neg_mem' := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Zsqrtd.im_neg] at *
    exact (dvd_neg).2 hz

def Sm (d b : ℤ) : Submodule ℤ (Zsqrtd d) where
  carrier := {z | b ∣ z.im}
  add_mem' := by
    intro z w hz hw
    simp only [Set.mem_ofPred_eq, Zsqrtd.im_add] at *
    exact dvd_add hz hw
  zero_mem' := by simp
  smul_mem' := by
    intro c z hz
    simp only [Set.mem_ofPred_eq] at *
    rw [zsmul_eq_mul, Zsqrtd.im_smul]
    exact dvd_mul_of_dvd_right hz _

theorem inv_val_eq {d : ℤ} (g : (Zsqrtd d)ˣ) :
    ((g⁻¹ : (Zsqrtd d)ˣ) : Zsqrtd d) = ((g : Zsqrtd d).norm : Zsqrtd d) * star (g : Zsqrtd d) := by
  have hn : (g : Zsqrtd d).norm = 1 ∨ (g : Zsqrtd d).norm = -1 := by
    have := (Zsqrtd.isUnit_iff_norm_isUnit (g : Zsqrtd d)).1 g.isUnit
    exact Int.isUnit_iff.1 this
  apply Units.inv_eq_of_mul_eq_one_right
  have h1 := Zsqrtd.norm_eq_mul_conj (g : Zsqrtd d)
  calc (g : Zsqrtd d) * (((g : Zsqrtd d).norm : Zsqrtd d) * star (g : Zsqrtd d))
      = ((g : Zsqrtd d).norm : Zsqrtd d) * ((g : Zsqrtd d) * star (g : Zsqrtd d)) := by ring
    _ = ((g : Zsqrtd d).norm : Zsqrtd d) * ((g : Zsqrtd d).norm : Zsqrtd d) := by rw [← h1]
    _ = 1 := by rcases hn with h | h <;> rw [h] <;> simp

theorem inv_im_dvd {d : ℤ} (g : (Zsqrtd d)ˣ) (b : ℤ) (h : b ∣ (g : Zsqrtd d).im) :
    b ∣ ((g⁻¹ : (Zsqrtd d)ˣ) : Zsqrtd d).im := by
  have h1 : ((g⁻¹ : (Zsqrtd d)ˣ) : Zsqrtd d).im = (g : Zsqrtd d).norm * (-(g : Zsqrtd d).im) := by
    rw [inv_val_eq]
    simp [Zsqrtd.im_mul]
  rw [h1]
  exact dvd_mul_of_dvd_right (dvd_neg.2 h) _

def Pb (d b : ℤ) : Subgroup (Zsqrtd d)ˣ where
  carrier := {g | b ∣ (g : Zsqrtd d).im ∧ b ∣ ((g⁻¹ : (Zsqrtd d)ˣ) : Zsqrtd d).im}
  mul_mem' := by
    intro g h hg hh
    refine ⟨?_, ?_⟩
    · have := (Sb d b).mul_mem (show (g : Zsqrtd d) ∈ Sb d b from hg.1)
        (show (h : Zsqrtd d) ∈ Sb d b from hh.1)
      rw [Units.val_mul]
      exact this
    · have := (Sb d b).mul_mem (show ((h⁻¹ : (Zsqrtd d)ˣ) : Zsqrtd d) ∈ Sb d b from hh.2)
        (show ((g⁻¹ : (Zsqrtd d)ˣ) : Zsqrtd d) ∈ Sb d b from hg.2)
      rw [mul_inv_rev, Units.val_mul]
      exact this
  one_mem' := by
    refine ⟨?_, ?_⟩ <;> simp
  inv_mem' := by
    intro g hg
    refine ⟨hg.2, ?_⟩
    simpa using hg.1

/-- The norm as a group homomorphism on units. -/
noncomputable def N (d : ℤ) : (Zsqrtd d)ˣ →* ℤˣ := Units.map (Zsqrtd.normMonoidHom (d := d))

theorem N_val {d : ℤ} (u : (Zsqrtd d)ˣ) : ((N d u : ℤˣ) : ℤ) = (u : Zsqrtd d).norm := by
  simp [N]
  rfl

theorem N_cases {d : ℤ} (u : (Zsqrtd d)ˣ) : N d u = 1 ∨ N d u = -1 := Int.units_eq_one_or _

/-- the inclusion of Pell solutions into units -/
noncomputable def phi (d : ℤ) : Pell.Solution₁ d →* (Zsqrtd d)ˣ := Unitary.toUnits

theorem phi_re {d : ℤ} (a : Pell.Solution₁ d) : ((phi d a : (Zsqrtd d)ˣ) : Zsqrtd d).re = a.x := rfl

theorem phi_im {d : ℤ} (a : Pell.Solution₁ d) : ((phi d a : (Zsqrtd d)ˣ) : Zsqrtd d).im = a.y := rfl

theorem phi_neg {d : ℤ} (a : Pell.Solution₁ d) : phi d (-a) = -1 * phi d a := by
  ext
  · simp [phi_re]
  · simp [phi_im]

theorem norm_one_gen {d : ℤ} {f : Pell.Solution₁ d} (hf : Pell.IsFundamental f)
    (u : (Zsqrtd d)ˣ) (hu : N d u = 1) :
    ∃ n : ℤ, u = phi d f ^ n ∨ u = -1 * phi d f ^ n := by
  have hnorm : (u : Zsqrtd d).norm = 1 := by rw [← N_val, hu]; simp
  have hmem : (u : Zsqrtd d) ∈ unitary (Zsqrtd d) := Zsqrtd.norm_eq_one_iff_mem_unitary.1 hnorm
  obtain ⟨n, hn⟩ := hf.eq_zpow_or_neg_zpow (⟨(u : Zsqrtd d), hmem⟩ : Pell.Solution₁ d)
  refine ⟨n, ?_⟩
  have hu' : u = phi d (⟨(u : Zsqrtd d), hmem⟩ : Pell.Solution₁ d) := by
    ext
    · rfl
    · rfl
  rcases hn with h | h
  · left
    rw [hu', h, map_zpow]
  · right
    rw [hu', h, phi_neg, map_zpow]

theorem N_phi {d : ℤ} (f : Pell.Solution₁ d) : N d (phi d f) = 1 := by
  apply Units.ext
  rw [N_val]
  have h := Zsqrtd.norm_eq_one_iff_mem_unitary.2 f.2
  exact h

theorem no_sq_one {d : ℤ} (hd : 0 < d) (hsq : ¬ IsSquare d) (w : (Zsqrtd d)ˣ)
    (h2 : w ^ 2 = 1) (hN : N d w = -1) : False := by
  have h3 : (w : Zsqrtd d) ^ 2 = 1 := by
    have := congrArg (fun x : (Zsqrtd d)ˣ => (x : Zsqrtd d)) h2
    simpa using this
  have hnorm : (w : Zsqrtd d).norm = -1 := by rw [← N_val, hN]; simp
  have hre := congrArg Zsqrtd.re h3
  have him := congrArg Zsqrtd.im h3
  rw [Zsqrtd.norm_def] at hnorm
  simp only [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one, Zsqrtd.im_one] at hre him
  have hc : (w : Zsqrtd d).re = 0 := by nlinarith
  have hde : d * ((w : Zsqrtd d).im * (w : Zsqrtd d).im) = 1 := by
    rw [hc] at hnorm
    linarith
  have hd1 : d = 1 := Int.eq_one_of_mul_eq_one_right hd.le hde
  exact hsq ⟨1, by rw [hd1]; norm_num⟩

theorem exists_gen {d : ℤ} (hd : 0 < d) (hsq : ¬ IsSquare d) :
    ∃ v : (Zsqrtd d)ˣ, ∀ u : (Zsqrtd d)ˣ, ∃ k : ℤ, u = v ^ k ∨ u = -1 * v ^ k := by
  obtain ⟨f, hf⟩ := Pell.IsFundamental.exists_of_not_isSquare hd hsq
  set F : (Zsqrtd d)ˣ := phi d f with hF
  have hNF : N d F = 1 := N_phi f
  by_cases hex : ∃ u₀ : (Zsqrtd d)ˣ, N d u₀ = -1
  · obtain ⟨u₀, hu₀⟩ := hex
    have h2 : N d (u₀ ^ 2) = 1 := by rw [map_pow, hu₀]; simp
    obtain ⟨n, hn⟩ := norm_one_gen hf (u₀ ^ 2) h2
    have hn' : u₀ ^ 2 = F ^ n := by
      rcases hn with h | h
      · exact h
      · exfalso
        have hre := congrArg (fun x : (Zsqrtd d)ˣ => ((x : Zsqrtd d)).re) h
        have hFn : F ^ n = phi d (f ^ n) := by rw [hF, map_zpow]
        have hpos : 0 < (f ^ n).x := Pell.Solution₁.x_zpow_pos hf.x_pos n
        rw [hFn] at hre
        simp only [pow_two, Zsqrtd.re_mul, Units.val_mul,
          Units.val_neg, Units.val_one, Zsqrtd.re_neg, Zsqrtd.re_one] at hre
        have hphi : ((phi d (f ^ n) : (Zsqrtd d)ˣ) : Zsqrtd d).re = (f ^ n).x := phi_re _
        have hh : (u₀ : Zsqrtd d).re * (u₀ : Zsqrtd d).re
            + d * (u₀ : Zsqrtd d).im * (u₀ : Zsqrtd d).im = -(f ^ n).x := by
          rw [← hphi]
          simpa using hre
        nlinarith [mul_self_nonneg (u₀ : Zsqrtd d).re, mul_self_nonneg (u₀ : Zsqrtd d).im,
          mul_nonneg hd.le (mul_self_nonneg (u₀ : Zsqrtd d).im)]
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' n
    · exfalso
      set w : (Zsqrtd d)ˣ := u₀ * F ^ (-m) with hw
      have hwN : N d w = -1 := by
        rw [hw, map_mul, map_zpow, hu₀, hNF]; simp
      have hw2 : w ^ 2 = 1 := by
        rw [hw, mul_pow, hn', ← zpow_natCast (F ^ (-m)) 2, ← zpow_mul, ← zpow_add, hm]
        have : (2 * m + -m * ((2 : ℕ) : ℤ)) = 0 := by push_cast; ring
        rw [this, zpow_zero]
      exact no_sq_one hd hsq w hw2 hwN
    · set v : (Zsqrtd d)ˣ := u₀ * F ^ (-m) with hv
      have hvN : N d v = -1 := by
        rw [hv, map_mul, map_zpow, hu₀, hNF]; simp
      have hv2 : v ^ 2 = F := by
        rw [hv, mul_pow, hn', ← zpow_natCast (F ^ (-m)) 2, ← zpow_mul, ← zpow_add, hm]
        have : (2 * m + 1 + -m * ((2 : ℕ) : ℤ)) = 1 := by push_cast; ring
        rw [this, zpow_one]
      refine ⟨v, ?_⟩
      intro u
      have hFk : ∀ k : ℤ, F ^ k = v ^ (2 * k) := by
        intro k
        rw [← hv2, ← zpow_natCast v 2, ← zpow_mul]
        norm_num
      rcases N_cases u with hu | hu
      · obtain ⟨k, hk | hk⟩ := norm_one_gen hf u hu
        · exact ⟨2 * k, Or.inl (by rw [hk, ← hFk])⟩
        · exact ⟨2 * k, Or.inr (by rw [hk, ← hFk])⟩
      · have huv : N d (u * v⁻¹) = 1 := by
          rw [map_mul, map_inv, hu, hvN]; simp
        obtain ⟨k, hk | hk⟩ := norm_one_gen hf (u * v⁻¹) huv
        · refine ⟨2 * k + 1, Or.inl ?_⟩
          have : u = (u * v⁻¹) * v := by simp
          rw [this, hk]
          show F ^ k * v = _
          rw [hFk k, zpow_add_one]
        · refine ⟨2 * k + 1, Or.inr ?_⟩
          have : u = (u * v⁻¹) * v := by simp
          rw [this, hk]
          show -1 * F ^ k * v = _
          rw [hFk k, zpow_add_one, mul_assoc]
  · push Not at hex
    refine ⟨F, fun u => ?_⟩
    rcases N_cases u with hu | hu
    · exact norm_one_gen hf u hu
    · exact absurd hu (hex u)

theorem key {d : ℤ} (hd : 0 < d) (hsq : ¬ IsSquare d)
    (h : ∀ b : ℤ, (∀ u : (Zsqrtd d)ˣ, b ∣ (u : Zsqrtd d).im) → b ∣ 1) :
    ∃ x : ℤ, d = x ^ 2 + 1 ∨ d = x ^ 2 - 1 := by
  obtain ⟨v, hv⟩ := exists_gen hd hsq
  set b : ℤ := (v : Zsqrtd d).im with hb
  have hvP : v ∈ Pb d b := ⟨dvd_refl _, inv_im_dvd v b (dvd_refl _)⟩
  have hm1 : (-1 : (Zsqrtd d)ˣ) ∈ Pb d b := by
    refine ⟨?_, ?_⟩ <;> simp
  have hall : ∀ u : (Zsqrtd d)ˣ, b ∣ (u : Zsqrtd d).im := by
    intro u
    obtain ⟨k, hk | hk⟩ := hv u
    · have : u ∈ Pb d b := hk ▸ (Subgroup.zpow_mem _ hvP k)
      exact this.1
    · have : u ∈ Pb d b := hk ▸ (Subgroup.mul_mem _ hm1 (Subgroup.zpow_mem _ hvP k))
      exact this.1
  have hb1 : b ∣ 1 := h b hall
  have hunit : IsUnit b := isUnit_of_dvd_one hb1
  have hnorm : (v : Zsqrtd d).norm = 1 ∨ (v : Zsqrtd d).norm = -1 :=
    Int.isUnit_iff.1 ((Zsqrtd.isUnit_iff_norm_isUnit _).1 v.isUnit)
  have hee : (v : Zsqrtd d).im * (v : Zsqrtd d).im = 1 := by
    rcases Int.isUnit_iff.1 hunit with h1 | h1
    · rw [← hb, h1]; norm_num
    · rw [← hb, h1]; norm_num
  refine ⟨(v : Zsqrtd d).re, ?_⟩
  rw [Zsqrtd.norm_def] at hnorm
  rcases hnorm with h1 | h1
  · right
    linear_combination (-1) * h1 + (-d) * hee
  · left
    linear_combination (-1) * h1 + (-d) * hee

end Aux145701

open Aux145701 in
theorem OMA.solution : type_of% @OMA.S_mo_145701.main := by
  intro d hd hsq
  have hunit : ∀ b : ℤ, (∀ u : Zsqrtd d, IsUnit u → b ∣ u.im) →
      (∀ u : (Zsqrtd d)ˣ, b ∣ (u : Zsqrtd d).im) := fun b h u => h _ u.isUnit
  have hdvd : ∀ b : ℤ, (∀ u : (Zsqrtd d)ˣ, b ∣ (u : Zsqrtd d).im) → ∀ u : Zsqrtd d, IsUnit u →
      b ∣ u.im := by
    intro b h u hu
    have := h hu.unit
    simpa using this
  have back : (∃ x : ℤ, d = x ^ 2 + 1 ∨ d = x ^ 2 - 1) →
      ∃ x : ℤ, IsUnit (⟨x, 1⟩ : Zsqrtd d) := by
    rintro ⟨x, hx | hx⟩
    · refine ⟨x, ?_⟩
      rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff, Zsqrtd.norm_def]
      right
      simp only
      rw [hx]; ring
    · refine ⟨x, ?_⟩
      rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff, Zsqrtd.norm_def]
      left
      simp only
      rw [hx]; ring
  refine ⟨⟨fun h => ?_, fun hx => ?_⟩, ⟨fun h => ?_, fun hx => ?_⟩⟩
  · refine key hd hsq (fun b hb => ?_)
    have hle : Subring.closure {u : Zsqrtd d | IsUnit u} ≤ Sb d b :=
      Subring.closure_le.2 (fun u hu => hdvd b hb u hu)
    rw [h] at hle
    have hs : (Zsqrtd.sqrtd : Zsqrtd d) ∈ Sb d b := hle trivial
    exact hs
  · obtain ⟨x, hxu⟩ := back hx
    rw [eq_top_iff]
    intro z _
    have hz : z = ((z.re : ℤ) : Zsqrtd d) + ((z.im : ℤ) : Zsqrtd d) *
        ((⟨x, 1⟩ : Zsqrtd d) - ((x : ℤ) : Zsqrtd d)) := by
      ext <;> simp
    rw [hz]
    refine Subring.add_mem _ (intCast_mem _ _) (Subring.mul_mem _ (intCast_mem _ _)
      (Subring.sub_mem _ (Subring.subset_closure hxu) (intCast_mem _ _)))
  · refine key hd hsq (fun b hb => ?_)
    have hle : Submodule.span ℤ {u : Zsqrtd d | IsUnit u} ≤ Sm d b :=
      Submodule.span_le.2 (fun u hu => hdvd b hb u hu)
    rw [h] at hle
    have hs : (Zsqrtd.sqrtd : Zsqrtd d) ∈ Sm d b := hle trivial
    exact hs
  · obtain ⟨x, hxu⟩ := back hx
    rw [eq_top_iff]
    intro z _
    have hz : z = (z.re - z.im * x) • (1 : Zsqrtd d) + z.im • (⟨x, 1⟩ : Zsqrtd d) := by
      ext <;> simp
    rw [hz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span isUnit_one))
      (Submodule.smul_mem _ _ (Submodule.subset_span hxu))
