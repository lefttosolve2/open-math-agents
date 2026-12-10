import OMAStatements.S_mo_380812
import Mathlib

-- Problem: mo-380812
-- Upstream: https://mathoverflow.net/questions/380812
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated


namespace OMA.Aux_mo_380812
open scoped ZeroObject

open OMA.S_mo_380812

section
variable {C : Type} [Category.{0} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {G : Type} [AddCommGroup G]

lemma val_zero (χ : AdditiveInvariant C G) : χ.val (0 : C) = 0 := by
  have h := χ.map_distTriang (contractible_distinguished (0 : C))
  change χ.val 0 = χ.val 0 + χ.val 0 at h
  exact add_left_cancel (by simpa only [add_zero] using h.symm)

lemma val_iso (χ : AdditiveInvariant C G) {X Y : C} (e : X ≅ Y) :
    χ.val X = χ.val Y := by
  let T := Triangle.mk e.hom (0 : Y ⟶ (0 : C)) 0
  have hT : T ∈ distTriang C :=
    (Triangle.distinguished_iff_of_isZero₃ T (isZero_zero C)).2 (by change IsIso e.hom; infer_instance)
  have h := χ.map_distTriang hT
  change χ.val Y = χ.val X + χ.val 0 at h
  simpa only [val_zero χ, add_zero] using h.symm

variable [IsTriangulated C]

lemma vanishes (t : TStructure C) (hb : ∀ X : C, t.bounded X)
    (χ : AdditiveInvariant C G) (hh : ∀ A : C, t.heart A → χ.val A = 0)
    (X : C) : χ.val X = 0 := by
  have eqdeg : ∀ a : ℤ, ∀ Y : C, t.IsLE Y a → t.IsGE Y a → χ.val Y = 0 := by
    intro a
    refine Int.inductionOn' a 0 ?_ ?_ ?_
    · intro Y h₁ h₂
      exact hh Y ((t.mem_heart_iff Y).2 ⟨h₁, h₂⟩)
    · intro k hk ih Y h₁ h₂
      have h := ih (Y⟦(1 : ℤ)⟧) (t.isLE_shift Y (k + 1) 1 k)
        (t.isGE_shift Y (k + 1) 1 k)
      rw [χ.map_shift_one, neg_eq_zero] at h
      exact h
    · intro k hk ih Y h₁ h₂
      have h := ih (Y⟦(-1 : ℤ)⟧) (t.isLE_shift Y (k - 1) (-1) k)
        (t.isGE_shift Y (k - 1) (-1) k)
      have h' := χ.map_shift_one (Y⟦(-1 : ℤ)⟧)
      have e : Y⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ Y :=
        (shiftEquiv C (1 : ℤ)).counitIso.app Y
      rw [← val_iso χ e, h', h, neg_zero]
  have interval : ∀ (n : ℕ) (a : ℤ) (Y : C),
      t.IsGE Y a → t.IsLE Y (a + n) → χ.val Y = 0 := by
    intro n
    induction n with
    | zero =>
      intro a Y h₁ h₂
      exact eqdeg a Y (by simpa using h₂) h₁
    | succ n ih =>
      intro a Y h₁ h₂
      have hA₁ : t.IsGE ((t.truncLT (a + 1)).obj Y) a := inferInstance
      have hA₂ : t.IsLE ((t.truncLT (a + 1)).obj Y) a := inferInstance
      have hB₁ : t.IsGE ((t.truncGE (a + 1)).obj Y) (a + 1) := inferInstance
      have hB₂ : t.IsLE ((t.truncGE (a + 1)).obj Y) (a + 1 + (n : ℤ)) := by
        have hB : t.IsLE ((t.truncGE (a + 1)).obj Y) (a + (Nat.succ n : ℕ)) := inferInstance
        convert hB using 1; omega
      have h := χ.map_distTriang (t.triangleLTGE_distinguished (a + 1) Y)
      change χ.val Y = χ.val ((t.truncLT (a + 1)).obj Y) +
        χ.val ((t.truncGE (a + 1)).obj Y) at h
      rw [eqdeg a _ hA₂ hA₁, ih (a + 1) _ hB₁ hB₂, add_zero] at h
      exact h
  obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := hb X
  by_cases hab : a ≤ b
  · exact interval (b - a).toNat a X ha (by
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ b - a)]
      convert hb' using 1; omega)
  · have hz := t.isZero X b a (by omega)
    exact hh X ((t.mem_heart_iff X).2 ⟨t.isLE_of_isZero hz 0, t.isGE_of_isZero hz 0⟩)

end

lemma lattice (p q : ℤ) (hq : 0 < q) :
    AddSubgroup.closure (FixedSlopeLattice p q) ≠ ⊤ ∧
    AddSubgroup.closure (TiltedHeartLattice p q) = ⊤ := by
  constructor
  · let H : AddSubgroup (ℤ × ℤ) :=
      { carrier := FixedSlopeLattice p q
        zero_mem' := by simp [FixedSlopeLattice]
        add_mem' := by
          intro a b ha hb
          change q * a.2 = p * a.1 at ha
          change q * b.2 = p * b.1 at hb
          change q * (a.2 + b.2) = p * (a.1 + b.1)
          rw [mul_add, mul_add, ha, hb]
        neg_mem' := by
          intro a ha
          change q * a.2 = p * a.1 at ha
          change q * (-a.2) = p * (-a.1)
          rw [mul_neg, mul_neg, ha] }
    have hle : AddSubgroup.closure (FixedSlopeLattice p q) ≤ H :=
      (AddSubgroup.closure_le H).2 (fun _ h => h)
    intro he
    have hm : ((0, 1) : ℤ × ℤ) ∈ AddSubgroup.closure (FixedSlopeLattice p q) := by
      rw [he]
      trivial
    have h := hle hm
    change q * 1 = p * 0 at h
    omega
  · let H := AddSubgroup.closure (TiltedHeartLattice p q)
    have he₂ : ((0, 1) : ℤ × ℤ) ∈ H := by
      apply AddSubgroup.subset_closure
      exact Or.inr (Or.inr (by simp))
    let d := max p 0 + 1
    have hd : p < q * d := by
      have hd₁ : p < d := by dsimp [d]; omega
      have hd₂ : 0 ≤ d := by dsimp [d]; omega
      have h' := mul_nonneg (show 0 ≤ q - 1 by omega) hd₂
      nlinarith
    have hv : ((1, d) : ℤ × ℤ) ∈ H := by
      apply AddSubgroup.subset_closure
      refine Or.inl ?_
      simpa using hd
    have he₁ : ((1, 0) : ℤ × ℤ) ∈ H := by
      have h := H.sub_mem hv (H.zsmul_mem he₂ d)
      simpa [Prod.smul_mk] using h
    apply (AddSubgroup.eq_top_iff' _).2
    rintro ⟨r, s⟩
    have h := H.add_mem (H.zsmul_mem he₁ r) (H.zsmul_mem he₂ s)
    simpa [Prod.smul_mk] using h

end OMA.Aux_mo_380812

open OMA.S_mo_380812 OMA.Aux_mo_380812

theorem OMA.solution : type_of% @OMA.S_mo_380812.main := by
  refine ⟨?_, ?_, lattice⟩
  · intro C _ _ _ _ _ _ _ t hb G _ χ hh X
    exact vanishes t hb χ hh X
  · intro C _ _ _ _ _ _ _ rk deg hex p q hq S hS ht
    obtain ⟨O, L, hOr, hOd, hLr, hLd⟩ := hex
    obtain ⟨t, hb, ht⟩ := ht
    let χ : AdditiveInvariant C ℤ :=
      { val := fun X => q * deg.val X - p * rk.val X
        map_distTriang := by
          intro T hT
          rw [deg.map_distTriang hT, rk.map_distTriang hT]
          ring
        map_shift_one := by
          intro X
          rw [deg.map_shift_one, rk.map_shift_one]
          ring }
    have hh : ∀ A : C, t.heart A → χ.val A = 0 := by
      intro A hA
      rw [ht] at hA
      have h := hS A hA
      change q * deg.val A = p * rk.val A at h
      change q * deg.val A - p * rk.val A = 0
      omega
    have hO := vanishes t hb χ hh O
    have hL := vanishes t hb χ hh L
    change q * deg.val O - p * rk.val O = 0 at hO
    change q * deg.val L - p * rk.val L = 0 at hL
    rw [hOr, hOd, mul_zero, mul_one] at hO
    rw [hLr, hLd, mul_one, mul_one] at hL
    omega
