import OMAStatements.S_arxiv_1905_02246
import Mathlib

private theorem central_of_mul_right {D : Type*} [DivisionRing D]
    (x c : D) (hc : c ∈ Subring.center D)
    (hxc : x * c ∈ Subring.center D) (hc0 : c ≠ 0) :
    x ∈ Subring.center D := by
  apply Subring.mem_center_iff.mpr
  intro z
  apply mul_right_cancel₀ hc0
  calc
    (z * x) * c = z * (x * c) := by rw [mul_assoc]
    _ = (x * c) * z := (Subring.mem_center_iff.mp hxc) z
    _ = (x * z) * c := by
      calc
        (x * c) * z = x * (c * z) := by rw [mul_assoc]
        _ = x * (z * c) := by rw [← (Subring.mem_center_iff.mp hc) z]
        _ = (x * z) * c := by rw [mul_assoc]

private theorem mapped_commute {D L : Type*} [DivisionRing D] [Field L]
    (ι : L →+* D) (x y : L) : Commute (ι x) (ι y) := by
  change (ι x) * (ι y) = (ι y) * (ι x)
  rw [← map_mul, ← map_mul, mul_comm x y]

private theorem center_image_from_not_fixed {D L : Type*} [DivisionRing D] [Field L]
    (ι : L →+* D) (σ : L ≃+* L)
    (hratio : ∀ x : L, x ≠ 0 → ι (x⁻¹ * σ x) ∈ Subring.center D)
    (x : L) (hxfix : σ x ≠ x) :
    ι x ∈ Subring.center D := by
  have hx : x ≠ 0 := by
    intro h
    apply hxfix
    simp [h]
  have hx1 : x + 1 ≠ 0 := by
    intro hz
    have hh : x = -1 := by
      calc
        x = (x + 1) - 1 := by ring
        _ = -1 := by simp [hz]
    apply hxfix
    simp [hh]
  let c : D := ι (x⁻¹ * σ x)
  let d : D := ι ((x + 1)⁻¹ * σ (x + 1))
  have hc : c ∈ Subring.center D := hratio x hx
  have hd : d ∈ Subring.center D := hratio (x + 1) hx1
  have hcσ : ι x * c = ι (σ x) := by
    calc
      ι x * c = ι (x * (x⁻¹ * σ x)) := by simp [c, map_mul]
      _ = ι (σ x) := by rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have hdσ : ι (x + 1) * d = ι (σ (x + 1)) := by
    calc
      ι (x + 1) * d = ι ((x + 1) * ((x + 1)⁻¹ * σ (x + 1))) := by simp [d, map_mul]
      _ = ι (σ (x + 1)) := by rw [← mul_assoc, mul_inv_cancel₀ hx1, one_mul]
  have hraw : ι x * c + 1 = ι x * d + d := by
    calc
      ι x * c + 1 = ι (σ x) + ι (1:L) := by simp [hcσ]
      _ = ι (σ (x + 1)) := by simp
      _ = ι (x + 1) * d := hdσ.symm
      _ = ι x * d + d := by simp [map_add, add_mul]
  have hcd : c ≠ d := by
    intro h
    have heq : ι x * c + 1 = ι x * c + c := by simpa [h] using hraw
    have h1 : (1:D) = c := add_left_cancel heq
    have hximage : ι (σ x) = ι x := by
      calc
        _ = ι x * c := hcσ.symm
        _ = ι x := by rw [← h1, mul_one]
    exact hxfix ((RingHom.injective ι) hximage)
  have hcsub : c - d ∈ Subring.center D := (Subring.center D).sub_mem hc hd
  have hsub : ι x * (c - d) = d - 1 := by
    rw [mul_sub]
    calc
      ι x * c - ι x * d = (ι x * c + 1) - (ι x * d + 1) := by abel
      _ = (ι x * d + d) - (ι x * d + 1) := by rw [hraw]
      _ = d - 1 := by abel
  have hmem : ι x * (c - d) ∈ Subring.center D := by
    rw [hsub]
    exact (Subring.center D).sub_mem hd (Subring.center D).one_mem
  exact central_of_mul_right (ι x) (c - d) hcsub hmem (sub_ne_zero.mpr hcd)

private theorem all_mapped_central {D L : Type*} [DivisionRing D] [Field L]
    (ι : L →+* D) (σ : L ≃+* L)
    (hne : ∃ w : L, σ w ≠ w)
    (hratio : ∀ x : L, x ≠ 0 → ι (x⁻¹ * σ x) ∈ Subring.center D) :
    ∀ x : L, ι x ∈ Subring.center D := by
  intro x
  by_contra hx
  obtain ⟨w, hw⟩ := hne
  have hfix : σ x = x := by
    by_contra hn
    exact hx (center_image_from_not_fixed ι σ hratio x hn)
  have hwcent : ι w ∈ Subring.center D := center_image_from_not_fixed ι σ hratio w hw
  have hsum_not : ι (x + w) ∉ Subring.center D := by
    intro hsum
    apply hx
    have heq : ι x = ι (x + w) - ι w := by simp
    rw [heq]
    exact (Subring.center D).sub_mem hsum hwcent
  have hsumfix : σ (x + w) = x + w := by
    by_contra hn
    exact hsum_not (center_image_from_not_fixed ι σ hratio (x + w) hn)
  have hwfix : σ w = w := by
    have heq : σ x + σ w = x + w := by simpa using hsumfix
    rw [hfix] at heq
    exact add_left_cancel heq
  exact hw hwfix

private theorem division_ring_commutative {D L : Type*} [DivisionRing D] [Field L]
    (ι : L →+* D)
    (hmax : ∀ d : D, (∀ x : L, Commute d (ι x)) → d ∈ Set.range ι)
    (σ : L ≃+* L) (hne : ∃ x : L, σ x ≠ x)
    (hratio : ∀ x : L, x ≠ 0 → ι (x⁻¹ * σ x) ∈ Subring.center D) :
    ∀ a b : D, a * b = b * a := by
  have hall := all_mapped_central ι σ hne hratio
  have hsurj : Function.Surjective ι := by
    intro d
    apply hmax d
    intro x
    exact (Subring.mem_center_iff.mp (hall x)) d
  intro a b
  obtain ⟨x, hx⟩ := hsurj a
  obtain ⟨y, hy⟩ := hsurj b
  rw [← hx, ← hy]
  exact mapped_commute ι x y

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02246.main := by
  intro D L _ _ ι hmax σ hne hratio a b
  exact division_ring_commutative ι hmax σ hne hratio a b
