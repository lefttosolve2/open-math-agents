import OMAStatements.S_mo_420541
import Mathlib
open OMA.S_mo_420541

private theorem class_iff {G : Type*} [Group G] (x y : G) : IsConj x y ↔ ∃ g : G, g⁻¹ * x * g = y := by
  rw [isConj_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a⁻¹, by simpa using ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a⁻¹, by simpa using ha⟩

theorem OMA.solution : type_of% @OMA.S_mo_420541.main := by
  classical
  intro G _ _ P U _ hn x
  let A := {g : G // g⁻¹ * x * g ∈ U}
  let B := {u : U // IsConj x (u : G)}
  let C := Subgroup.centralizer ({x} : Set G)
  let F := fiber P U x
  let r (c : F) : G := c.property.choose
  have rq (c : F) : (r c : G ⧸ P) = c.val := c.property.choose_spec.1
  have ru (c : F) : (r c)⁻¹ * x * r c ∈ U := c.property.choose_spec.2
  let q (a : A) : F := ⟨(a.val : G ⧸ P), a.val, rfl, a.property⟩
  let e : A ≃ F × P := {
    toFun := fun a => (q a, ⟨(r (q a))⁻¹ * a.val, QuotientGroup.eq.mp (rq (q a))⟩)
    invFun := fun (c,p) => ⟨r c * p.val, by
      have h := (Subgroup.mem_normalizer_iff.mp (hn (P.inv_mem p.property)) ((r c)⁻¹ * x * r c)).mp (ru c)
      simpa [mul_assoc] using h⟩
    left_inv := by intro a; apply Subtype.ext; simp
    right_inv := by
      rintro ⟨c,p⟩
      have hq : ∀ a : A, a.val = r c * p.val → q a = c := by
        intro a ha
        apply Subtype.ext
        change (a.val : G ⧸ P) = c.val
        rw [ha, ← rq c]
        apply Eq.symm
        apply QuotientGroup.eq.mpr
        simpa using p.property
      dsimp only
      ext1
      · exact hq _ rfl
      · apply Subtype.ext
        change (r (q ⟨r c * p.val, _⟩))⁻¹ * (r c * p.val) = p.val
        rw [hq _ rfl]; simp }
  let t (b : B) := ((class_iff x b.val.val).mp b.property).choose
  have ht (b : B) : (t b)⁻¹ * x * t b = b.val.val := ((class_iff x b.val.val).mp b.property).choose_spec
  let f (a : A) : B := ⟨⟨_,a.property⟩,(class_iff _ _).mpr ⟨a.val,rfl⟩⟩
  have commute (a : A) : a.val * (t (f a))⁻¹ ∈ C := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have h := ht (f a)
    change (t (f a))⁻¹ * x * t (f a) = a.val⁻¹ * x * a.val at h
    calc
      a.val * (t (f a))⁻¹ * x = a.val * ((t (f a))⁻¹ * x * t (f a)) * (t (f a))⁻¹ := by group
      _ = _ := by rw [h]; group
  have prodconj (z : C) (b : B) : (z.val * t b)⁻¹ * x * (z.val * t b) = b.val.val := by
    have hz := Subgroup.mem_centralizer_singleton_iff.mp z.property
    calc
      _ = (t b)⁻¹ * (z.val⁻¹ * (x * z.val)) * t b := by group
      _ = _ := by rw [← hz]; simpa using ht b
  let d : A ≃ C × B := {
    toFun := fun a => (⟨_,commute a⟩, f a)
    invFun := fun (z,b) => ⟨z.val * t b, by rw [prodconj]; exact b.val.property⟩
    left_inv := by intro a; apply Subtype.ext; simp
    right_inv := by
      rintro ⟨z,b⟩
      have hf : ∀ a : A, a.val = z.val * t b → f a = b := by
        intro a ha
        apply Subtype.ext; apply Subtype.ext
        change a.val⁻¹ * x * a.val = b.val.val
        rw [ha, prodconj]
      dsimp only
      ext1
      · apply Subtype.ext
        change z.val * t b * (t (f ⟨z.val * t b,_⟩))⁻¹ = z.val
        rw [hf _ rfl]; simp
      · exact hf _ rfl }
  have h := Nat.card_congr (e.symm.trans d)
  rw [Nat.card_prod, Nat.card_prod] at h
  change Nat.card F = Nat.card C * Nat.card B / Nat.card P
  rw [← h, Nat.mul_div_cancel _ Nat.card_pos]
