import OMAStatements.S_mo_228422

/-!
Independent sign-twist classification. Source: Curt, MO228422;
statement @AndrewG179, PR #140503. Generic zpow/unit facts from Mathlib.
-/

namespace D8TwoSigns

variable {G A : Type*} [Group G] [CommGroup A]

def twist (α : G →* ℤˣ) (χ : G → A) (g : G) : A := χ g ^ (α g : ℤ)

lemma twice (α : G →* ℤˣ) (χ : G → A) (g : G) :
    twist α (twist α χ) g = χ g := by
  change (χ g ^ (α g : ℤ)) ^ (α g : ℤ) = χ g
  rw [← zpow_mul, Int.units_coe_mul_self, zpow_one]

lemma twist_mul_iff (α : G →* ℤˣ) (χ : G → A) (g h : G) :
    (twist α χ (g * h) = twist α χ g * twist α χ h) ↔
      χ (g * h) = χ g ^ (α h : ℤ) * χ h ^ (α g : ℤ) := by
  have hgh : (α g : ℤ) * (α (g * h) : ℤ) = (α h : ℤ) := by
    rw [map_mul, Units.val_mul, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  have hhg : (α h : ℤ) * (α (g * h) : ℤ) = (α g : ℤ) := by
    rw [map_mul, Units.val_mul]
    calc
      (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) =
          (α g : ℤ) * ((α h : ℤ) * (α h : ℤ)) := by ring
      _ = (α g : ℤ) := by rw [Int.units_coe_mul_self, mul_one]
  constructor
  · intro H
    have H' := congrArg (fun z : A => z ^ (α (g * h) : ℤ)) H
    simpa only [twist, mul_zpow, ← zpow_mul, Int.units_coe_mul_self,
      zpow_one, hgh, hhg] using H'
  · intro H
    have H' := congrArg (fun z : A => z ^ (α (g * h) : ℤ)) H
    simpa only [twist, mul_zpow, ← zpow_mul, hgh, hhg] using H'

theorem classification (α : G →* ℤˣ) (χ : G → A) :
    (χ 1 = 1 ∧ (∀ g h, χ (g * h) = χ (h * g)) ∧
      ∀ g h, χ (g * h) = χ g ^ (α h : ℤ) * χ h ^ (α g : ℤ)) ↔
      ∃! ρ : G →* A, ∀ g, χ g = ρ g ^ (α g : ℤ) := by
  constructor
  · rintro ⟨h1, _, hmul⟩
    let ρ : G →* A :=
      { toFun := twist α χ
        map_one' := by simp [twist, h1]
        map_mul' := fun g h => (twist_mul_iff α χ g h).2 (hmul g h) }
    refine ⟨ρ, ?_, ?_⟩
    · intro g
      change χ g = (twist α χ g) ^ (α g : ℤ)
      exact (twice α χ g).symm
    · intro σ hσ
      ext g
      change σ g = twist α χ g
      have H := congrArg (fun z : A => z ^ (α g : ℤ)) (hσ g)
      simpa only [twist, ← zpow_mul, Int.units_coe_mul_self, zpow_one] using H.symm
  · rintro ⟨ρ, hρ, _⟩
    have hχ : χ = twist α (fun g => ρ g) := by
      funext g
      exact hρ g
    have ht : twist α χ = fun g => ρ g := by
      rw [hχ]
      funext g
      exact twice α (fun g => ρ g) g
    refine ⟨?_, ?_, ?_⟩
    · simpa only [map_one, Units.val_one, zpow_one] using hρ 1
    · intro g h
      rw [hρ (g * h), hρ (h * g)]
      simp only [map_mul, mul_comm]
    · intro g h
      apply (twist_mul_iff α χ g h).1
      rw [congrFun ht (g * h), congrFun ht g, congrFun ht h]
      exact ρ.map_mul g h

end D8TwoSigns

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  exact D8TwoSigns.classification α χ
