import OMAStatements.S_mo_419171

namespace OMA.X_mo_419171

open OMA.S_mo_419171

theorem quot_ineq {X : Type} [AddCommGroup X] [Module ℝ X] (φ γ : X → ℝ) (S : Set X) (p : ℝ)
    (hS : Convex ℝ S) (hφ : ConvexOn ℝ Set.univ φ) (hγ : ConvexOn ℝ Set.univ γ)
    (hfeas : ∀ z ∈ S, γ z ≤ 0 → p ≤ φ z)
    (x y : X) (hx : x ∈ S) (hy : y ∈ S) (hgx : 0 < γ x) (hgy : γ y < 0) :
    (p - φ x) / γ x ≤ (φ y - p) / (-γ y) := by
  set A := γ x
  set B := -γ y
  have hB : 0 < B := by simp [B]; linarith
  have hAB : 0 < A + B := by linarith
  set s := B / (A + B)
  set t := A / (A + B)
  have hs : 0 ≤ s := by positivity
  have ht : 0 ≤ t := by positivity
  have hst : s + t = 1 := by
      simp only [s, t]; rw [← add_div, add_comm B A, div_self hAB.ne']
  have hz : s • x + t • y ∈ S := hS hx hy hs ht hst
  have hgz : γ (s • x + t • y) ≤ s * γ x + t * γ y := hγ.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst
  have hfz : φ (s • x + t • y) ≤ s * φ x + t * φ y := hφ.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst
  have e0 : s * γ x + t * γ y = 0 := by
    simp only [s, t, A, B]; field_simp; ring
  have hp := hfeas _ hz (by linarith)
  rw [div_le_div_iff₀ hgx hB]
  have e1 : s * φ x + t * φ y = (B * φ x + A * φ y) / (A + B) := by
    simp only [s, t]; field_simp
  rw [e1, le_div_iff₀ hAB] at hfz
  nlinarith [mul_le_mul_of_nonneg_right hp hAB.le]

theorem slater {X : Type} [AddCommGroup X] [Module ℝ X] (φ γ : X → ℝ) (S : Set X) (p : ℝ)
    (hS : Convex ℝ S) (hφ : ConvexOn ℝ Set.univ φ) (hγ : ConvexOn ℝ Set.univ γ)
    (hfeas : ∀ z ∈ S, γ z ≤ 0 → p ≤ φ z) (x0 : X) (hx0 : x0 ∈ S) (hg0 : γ x0 < 0) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ x ∈ S, p ≤ φ x + l * γ x := by
  set Q : Set ℝ := {q | ∃ y ∈ S, γ y < 0 ∧ q = (φ y - p) / (-γ y)} with hQ
  have hne : Q.Nonempty := ⟨_, x0, hx0, hg0, rfl⟩
  have hlow : ∀ q ∈ Q, 0 ≤ q := by
    rintro q ⟨y, hy, hgy, rfl⟩
    have := hfeas y hy hgy.le
    apply div_nonneg <;> linarith
  have hbdd : BddBelow Q := ⟨0, hlow⟩
  refine ⟨sInf Q, le_csInf hne hlow, fun x hx => ?_⟩
  rcases lt_trichotomy (γ x) 0 with h | h | h
  · have h1 : sInf Q ≤ (φ x - p) / (-γ x) := csInf_le hbdd ⟨x, hx, h, rfl⟩
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  · rw [h, mul_zero, add_zero]; exact hfeas x hx h.le
  · have h1 : (p - φ x) / γ x ≤ sInf Q := by
      apply le_csInf hne
      rintro q ⟨y, hy, hgy, rfl⟩
      exact quot_ineq φ γ S p hS hφ hγ hfeas x y hx hy h hgy
    rw [div_le_iff₀ h] at h1
    linarith

theorem eq_mult {X : Type} [AddCommGroup X] [Module ℝ X] (φ : X → ℝ) (b : X →ₗ[ℝ] ℝ) (d p : ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (hfeas : ∀ z, b z + d = 0 → p ≤ φ z)
    (x1 y1 : X) (hx1 : 0 < b x1 + d) (hy1 : b y1 + d < 0) :
    ∃ v : ℝ, ∀ x, p ≤ φ x + v * (b x + d) := by
  set γ : X → ℝ := fun x => b x + d with hγdef
  have hγ : ConvexOn ℝ Set.univ γ := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    simp only [hγdef, map_add, map_smul, smul_eq_mul]
    have : d = s * d + t * d := by rw [← add_mul, hst, one_mul]
    linarith
  have hfeas' : ∀ z ∈ (Set.univ : Set X), γ z ≤ 0 → γ z = 0 → p ≤ φ z := fun z _ _ h => hfeas z h
  -- quotient inequality using exact affinity
  have qi : ∀ x y, 0 < γ x → γ y < 0 → (p - φ x) / γ x ≤ (φ y - p) / (-γ y) := by
    intro x y hgx hgy
    set A := γ x
    set B := -γ y
    have hB : 0 < B := by simp [B]; linarith
    have hAB : 0 < A + B := by linarith
    set s := B / (A + B)
    set t := A / (A + B)
    have hs : 0 ≤ s := by positivity
    have ht : 0 ≤ t := by positivity
    have hst : s + t = 1 := by
      simp only [s, t]; rw [← add_div, add_comm B A, div_self hAB.ne']
    have hgz : γ (s • x + t • y) = s * γ x + t * γ y := by
      simp only [hγdef, map_add, map_smul, smul_eq_mul]
      have : d = s * d + t * d := by rw [← add_mul, hst, one_mul]
      linarith
    have hfz : φ (s • x + t • y) ≤ s * φ x + t * φ y :=
      hφ.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst
    have e0 : s * γ x + t * γ y = 0 := by
      simp only [s, t, A, B]; field_simp; ring
    have hp := hfeas (s • x + t • y) (by
      show γ (s • x + t • y) = 0
      rw [hgz, e0])
    rw [div_le_div_iff₀ hgx hB]
    have e1 : s * φ x + t * φ y = (B * φ x + A * φ y) / (A + B) := by
      simp only [s, t]; field_simp
    rw [e1, le_div_iff₀ hAB] at hfz
    nlinarith [mul_le_mul_of_nonneg_right hp hAB.le]
  set Q : Set ℝ := {q | ∃ y, γ y < 0 ∧ q = (φ y - p) / (-γ y)} with hQ
  have hne : Q.Nonempty := ⟨_, y1, hy1, rfl⟩
  have hbdd : BddBelow Q := ⟨(p - φ x1) / γ x1, by
    rintro q ⟨y, hgy, rfl⟩; exact qi x1 y hx1 hgy⟩
  refine ⟨sInf Q, fun x => ?_⟩
  change p ≤ φ x + sInf Q * γ x
  rcases lt_trichotomy (γ x) 0 with h | h | h
  · have h1 : sInf Q ≤ (φ x - p) / (-γ x) := csInf_le hbdd ⟨x, h, rfl⟩
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  · rw [h, mul_zero, add_zero]; exact hfeas x h
  · have h1 : (p - φ x) / γ x ≤ sInf Q := by
      apply le_csInf hne
      rintro q ⟨y, hgy, rfl⟩
      exact qi x y h hgy
    rw [div_le_iff₀ h] at h1
    linarith

theorem X_main :
    ∀ (X : Type) [AddCommGroup X] [Module ℝ X] (f g : X → ℝ)
      (a b : X →ₗ[ℝ] ℝ) (c d p : ℝ),
      ConvexOn ℝ Set.univ f → ConvexOn ℝ Set.univ g →
      (∃ x, g x < 0 ∧ a x + c ≤ 0 ∧ b x + d = 0) →
      (∀ x, g x ≤ 0 → a x + c ≤ 0 → b x + d = 0 → p ≤ f x) →
      ∃ l m v : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
        ∀ x, p ≤ f x + l * g x + m * (a x + c) + v * (b x + d) := by
  intro X _ _ f g a b c d p hf hg hex hfeas
  obtain ⟨x0, hg0, ha0, hb0⟩ := hex
  have aff : ∀ (e : X →ₗ[ℝ] ℝ) (k : ℝ), ConvexOn ℝ Set.univ (fun x => e x + k) := by
    intro e k
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    have : k = s * k + t * k := by rw [← add_mul, hst, one_mul]
    linarith
  set F : Set X := {x | a x + c ≤ 0 ∧ b x + d = 0} with hFdef
  have hF : Convex ℝ F := by
    intro x hx y hy s t hs ht hst
    simp only [hFdef, Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    have hc : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
    have hd : d = s * d + t * d := by rw [← add_mul, hst, one_mul]
    constructor
    · nlinarith [mul_nonneg hs (by linarith [hx.1] : (0 : ℝ) ≤ -(a x + c)),
        mul_nonneg ht (by linarith [hy.1] : (0 : ℝ) ≤ -(a y + c))]
    · have e1 : s * b x + t * b y + d = s * (b x + d) + t * (b y + d) := by linarith
      rw [e1, hx.2, hy.2]; ring
  obtain ⟨l, hl, hl'⟩ := slater f g F p hF hf hg (fun z hz hgz => hfeas z hgz hz.1 hz.2)
    x0 ⟨ha0, hb0⟩ hg0
  set F2 : Set X := {x | b x + d = 0} with hF2def
  have hF2 : Convex ℝ F2 := by
    intro x hx y hy s t hs ht hst
    simp only [hF2def, Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    have hd : d = s * d + t * d := by rw [← add_mul, hst, one_mul]
    have e1 : s * b x + t * b y + d = s * (b x + d) + t * (b y + d) := by linarith
    rw [e1, hx, hy]; ring
  have hh : ConvexOn ℝ Set.univ (fun x => f x + l * g x) := hf.add (hg.smul hl)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ x ∈ F2, p ≤ f x + l * g x + m * (a x + c) := by
    by_cases hs : ∃ x1 ∈ F2, a x1 + c < 0
    · obtain ⟨x1, hx1, hx1'⟩ := hs
      exact slater (fun x => f x + l * g x) (fun x => a x + c) F2 p hF2 hh (aff a c)
        (fun z hz hz' => hl' z ⟨hz', hz⟩) x1 hx1 hx1'
    · push_neg at hs
      refine ⟨0, le_refl _, fun x hx => ?_⟩
      have hx' : b x + d = 0 := hx
      have h2 : (2 : ℝ) • x0 - x ∈ F2 := by
        show b ((2 : ℝ) • x0 - x) + d = 0
        rw [map_sub, map_smul, smul_eq_mul]; linarith
      have := hs _ h2
      rw [map_sub, map_smul, smul_eq_mul] at this
      have hax : a x + c ≤ 0 := by linarith
      have := hl' x ⟨hax, hx'⟩
      linarith
  have hk : ConvexOn ℝ Set.univ (fun x => f x + l * g x + m * (a x + c)) :=
    hh.add ((aff a c).smul hm)
  by_cases hb : ∀ x, b x = 0
  · have hd : d = 0 := by have := hb x0; linarith
    refine ⟨l, m, 0, hl, hm, fun x => ?_⟩
    have := hm' x (show b x + d = 0 by rw [hb x, hd]; ring)
    linarith
  · push_neg at hb
    obtain ⟨u, hu⟩ := hb
    have hx1 : b (x0 + (1 / b u) • u) + d = 1 := by
      rw [map_add, map_smul, smul_eq_mul, one_div, inv_mul_cancel₀ hu]; linarith
    have hy1 : b (x0 - (1 / b u) • u) + d = -1 := by
      rw [map_sub, map_smul, smul_eq_mul, one_div, inv_mul_cancel₀ hu]; linarith
    obtain ⟨v, hv⟩ := eq_mult (fun x => f x + l * g x + m * (a x + c)) b d p hk
      (fun z hz => hm' z hz) _ _ (by rw [hx1]; norm_num) (by rw [hy1]; norm_num)
    exact ⟨l, m, v, hl, hm, fun x => by have := hv x; linarith⟩

end OMA.X_mo_419171

theorem OMA.solution : type_of% @OMA.S_mo_419171.main := OMA.X_mo_419171.X_main
