import OMAStatements.S_mo_456890

namespace OMA.S_mo_456890.Sol

open OMA.S_mo_456890

lemma line_eq {l : Set (ℝ × ℝ)} (hl : IsLine l) {x y : ℝ × ℝ} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) :
    l = {p | (y.1 - x.1) * (p.2 - x.2) = (y.2 - x.2) * (p.1 - x.1)} := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  simp only [Set.mem_setOf_eq] at hx hy
  have hd : y.1 - x.1 ≠ 0 ∨ y.2 - x.2 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hxy
    exact Prod.ext (by linarith [h.1]) (by linarith [h.2])
  have hadb : a * (y.1 - x.1) + b * (y.2 - x.2) = 0 := by linarith
  ext p
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hp
    have hu : a * (p.1 - x.1) + b * (p.2 - x.2) = 0 := by linarith
    have h1 : a * ((p.1 - x.1) * (y.2 - x.2) - (p.2 - x.2) * (y.1 - x.1)) = 0 := by
      linear_combination (y.2 - x.2) * hu - (p.2 - x.2) * hadb
    have h2 : b * ((p.1 - x.1) * (y.2 - x.2) - (p.2 - x.2) * (y.1 - x.1)) = 0 := by
      linear_combination (p.1 - x.1) * hadb - (y.1 - x.1) * hu
    rcases hab with ha | hb
    · have := (mul_eq_zero.mp h1).resolve_left ha
      linarith
    · have := (mul_eq_zero.mp h2).resolve_left hb
      linarith
  · intro hp
    have h1 : (y.1 - x.1) * (a * (p.1 - x.1) + b * (p.2 - x.2)) = 0 := by
      linear_combination (p.1 - x.1) * hadb + b * hp
    have h2 : (y.2 - x.2) * (a * (p.1 - x.1) + b * (p.2 - x.2)) = 0 := by
      linear_combination (p.2 - x.2) * hadb - a * hp
    rcases hd with hd | hd
    · have := (mul_eq_zero.mp h1).resolve_left hd
      linarith
    · have := (mul_eq_zero.mp h2).resolve_left hd
      linarith

lemma line_unique {l₁ l₂ : Set (ℝ × ℝ)} (h₁ : IsLine l₁) (h₂ : IsLine l₂) {x y : ℝ × ℝ}
    (hxy : x ≠ y) (hx₁ : x ∈ l₁) (hy₁ : y ∈ l₁) (hx₂ : x ∈ l₂) (hy₂ : y ∈ l₂) : l₁ = l₂ := by
  rw [line_eq h₁ hx₁ hy₁ hxy, line_eq h₂ hx₂ hy₂ hxy]

lemma pts_finite {L : Set (Set (ℝ × ℝ))} (hL : L.Finite) (hl : ∀ l ∈ L, IsLine l) :
    (pts L).Finite := by
  have hsub : pts L ⊆ ⋃ l₁ ∈ L, ⋃ l₂ ∈ L, {p | l₁ ≠ l₂ ∧ p ∈ l₁ ∧ p ∈ l₂} := by
    intro p ⟨l₁, h₁, l₂, h₂, hne, hp₁, hp₂⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨l₁, h₁, l₂, h₂, hne, hp₁, hp₂⟩
  refine Set.Finite.subset (hL.biUnion fun l₁ h₁ => hL.biUnion fun l₂ h₂ => ?_) hsub
  apply Set.Subsingleton.finite
  intro p ⟨hne, hp₁, hp₂⟩ q ⟨_, hq₁, hq₂⟩
  by_contra hpq
  exact hne (line_unique (hl _ h₁) (hl _ h₂) hpq hp₁ hq₁ hp₂ hq₂)

lemma lns_finite {E : Set (ℝ × ℝ)} (hE : E.Finite) : (lns E).Finite := by
  have hsub : lns E ⊆ ⋃ x ∈ E, ⋃ y ∈ E, {l | IsLine l ∧ x ≠ y ∧ x ∈ l ∧ y ∈ l} := by
    intro l ⟨hl, x, hx, y, hy, hne, hxl, hyl⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨x, hx, y, hy, hl, hne, hxl, hyl⟩
  refine Set.Finite.subset (hE.biUnion fun x _ => hE.biUnion fun y _ => ?_) hsub
  apply Set.Subsingleton.finite
  intro l₁ ⟨h₁, hne, hx₁, hy₁⟩ l₂ ⟨h₂, _, hx₂, hy₂⟩
  exact line_unique h₁ h₂ hne hx₁ hy₁ hx₂ hy₂

lemma iter_finite {L : Set (Set (ℝ × ℝ))} (hL : L.Finite) (hl : ∀ l ∈ L, IsLine l) (k : ℕ) :
    (phi^[k] L).Finite ∧ ∀ l ∈ phi^[k] L, IsLine l := by
  induction k with
  | zero => exact ⟨hL, hl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨lns_finite (pts_finite ih.1 ih.2), fun l h => h.1⟩

lemma phi_mono {L L' : Set (Set (ℝ × ℝ))} (h : L ⊆ L') : phi L ⊆ phi L' := by
  intro l ⟨hl, x, hx, y, hy, hne, hxl, hyl⟩
  obtain ⟨a, ha, b, hb, hab, hxa, hxb⟩ := hx
  obtain ⟨c, hc, d, hd, hcd, hyc, hyd⟩ := hy
  exact ⟨hl, x, ⟨a, h ha, b, h hb, hab, hxa, hxb⟩, y, ⟨c, h hc, d, h hd, hcd, hyc, hyd⟩,
    hne, hxl, hyl⟩

/-- Membership criterion for `phi`. -/
lemma mem_phi {F : Set (Set (ℝ × ℝ))} {l : Set (ℝ × ℝ)} (hl : IsLine l) {x y : ℝ × ℝ}
    (hne : x ≠ y) (hxl : x ∈ l) (hyl : y ∈ l)
    {a b c d : Set (ℝ × ℝ)} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (hxa : x ∈ a) (hxb : x ∈ b)
    (hc : c ∈ F) (hd : d ∈ F) (hcd : c ≠ d) (hyc : y ∈ c) (hyd : y ∈ d) : l ∈ phi F :=
  ⟨hl, x, ⟨a, ha, b, hb, hab, hxa, hxb⟩, y, ⟨c, hc, d, hd, hcd, hyc, hyd⟩, hne, hxl, hyl⟩

def H (j : ℝ) : Set (ℝ × ℝ) := {p | p.2 = j}
def V (n : ℝ) : Set (ℝ × ℝ) := {p | p.1 = n}
def D1 (n : ℝ) : Set (ℝ × ℝ) := {p | p.1 - p.2 = n}
def D2 (n : ℝ) : Set (ℝ × ℝ) := {p | p.1 + p.2 = n}

lemma isLine_H (j : ℝ) : IsLine (H j) :=
  ⟨0, 1, j, Or.inr one_ne_zero, by ext p; simp [H]⟩
lemma isLine_V (n : ℝ) : IsLine (V n) :=
  ⟨1, 0, n, Or.inl one_ne_zero, by ext p; simp [V]⟩
lemma isLine_D1 (n : ℝ) : IsLine (D1 n) :=
  ⟨1, -1, n, Or.inl one_ne_zero, by ext p; simp [D1]; constructor <;> intro h <;> linarith⟩
lemma isLine_D2 (n : ℝ) : IsLine (D2 n) :=
  ⟨1, 1, n, Or.inl one_ne_zero, by ext p; simp [D2]⟩

lemma V_ne_H (n j : ℝ) : V n ≠ H j := by
  intro h
  have : ((n + 1, j) : ℝ × ℝ) ∈ V n := by rw [h]; simp [H]
  simp [V] at this

lemma H_ne_V (j n : ℝ) : H j ≠ V n := fun h => V_ne_H n j h.symm

lemma V_inj {n m : ℝ} (h : V n = V m) : n = m := by
  have : ((n, 0) : ℝ × ℝ) ∈ V m := by rw [← h]; simp [V]
  simpa [V] using this

def L0 : Set (Set (ℝ × ℝ)) := {H 0, H 1, H 2, V 0, V 1}

lemma L0_sub : L0 ⊆ phi L0 := by
  have hH0 : H 0 ∈ L0 := by simp [L0]
  have hH1 : H 1 ∈ L0 := by simp [L0]
  have hH2 : H 2 ∈ L0 := by simp [L0]
  have hV0 : V 0 ∈ L0 := by simp [L0]
  have hV1 : V 1 ∈ L0 := by simp [L0]
  intro l hl
  simp only [L0, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact mem_phi (isLine_H 0) (x := (0, 0)) (y := (1, 0)) (by simp) (by simp [H]) (by simp [H])
      hV0 hH0 (V_ne_H _ _) (by simp [V]) (by simp [H])
      hV1 hH0 (V_ne_H _ _) (by simp [V]) (by simp [H])
  · exact mem_phi (isLine_H 1) (x := (0, 1)) (y := (1, 1)) (by simp) (by simp [H]) (by simp [H])
      hV0 hH1 (V_ne_H _ _) (by simp [V]) (by simp [H])
      hV1 hH1 (V_ne_H _ _) (by simp [V]) (by simp [H])
  · exact mem_phi (isLine_H 2) (x := (0, 2)) (y := (1, 2)) (by simp) (by simp [H]) (by simp [H])
      hV0 hH2 (V_ne_H _ _) (by simp [V]) (by simp [H])
      hV1 hH2 (V_ne_H _ _) (by simp [V]) (by simp [H])
  · exact mem_phi (isLine_V 0) (x := (0, 0)) (y := (0, 1)) (by simp) (by simp [V]) (by simp [V])
      hV0 hH0 (V_ne_H _ _) (by simp [V]) (by simp [H])
      hV0 hH1 (V_ne_H _ _) (by simp [V]) (by simp [H])
  · exact mem_phi (isLine_V 1) (x := (1, 0)) (y := (1, 1)) (by simp) (by simp [V]) (by simp [V])
      hV1 hH0 (V_ne_H _ _) (by simp [V]) (by simp [H])
      hV1 hH1 (V_ne_H _ _) (by simp [V]) (by simp [H])

lemma L0_sub_iter (k : ℕ) : L0 ⊆ phi^[k] L0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact L0_sub.trans (phi_mono ih)

lemma step {F : Set (Set (ℝ × ℝ))} (hF : phi F = F) (h0 : H 0 ∈ F) (h1 : H 1 ∈ F)
    (h2 : H 2 ∈ F) (n : ℝ) (hn : V n ∈ F) (hn1 : V (n + 1) ∈ F) : V (n + 2) ∈ F := by
  have hD1 : D1 n ∈ F := by
    rw [← hF]
    exact mem_phi (isLine_D1 n) (x := (n, 0)) (y := (n + 1, 1)) (by simp)
      (by simp [D1]) (by simp [D1])
      hn h0 (V_ne_H _ _) (by simp [V]) (by simp [H])
      hn1 h1 (V_ne_H _ _) (by simp [V]) (by simp [H])
  have hD2 : D2 (n + 2) ∈ F := by
    rw [← hF]
    exact mem_phi (isLine_D2 (n + 2)) (x := (n, 2)) (y := (n + 1, 1)) (by simp)
      (by simp [D2]; try ring) (by simp [D2]; try ring)
      hn h2 (V_ne_H _ _) (by simp [V]) (by simp [H])
      hn1 h1 (V_ne_H _ _) (by simp [V]) (by simp [H])
  rw [← hF]
  refine mem_phi (isLine_V (n + 2)) (x := (n + 2, 2)) (y := (n + 2, 0)) (by simp)
    (by simp [V]) (by simp [V])
    hD1 h2 ?_ (by simp [D1]) (by simp [H])
    hD2 h0 ?_ (by simp [D2]) (by simp [H])
  · intro h
    have : ((n, 0) : ℝ × ℝ) ∈ H 2 := by rw [← h]; simp [D1]
    simp [H] at this
  · intro h
    have : ((n, 2) : ℝ × ℝ) ∈ H 0 := by rw [← h]; simp [D2]; try ring
    simp [H] at this

end OMA.S_mo_456890.Sol

open OMA.S_mo_456890 OMA.S_mo_456890.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_456890.main := by
  have hfin : L0.Finite := by unfold L0; exact Set.toFinite _
  have hlines : ∀ l ∈ L0, IsLine l := by
    intro l hl
    simp only [L0, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact isLine_H _ | exact isLine_V _
  refine ⟨L0, hfin, hlines, ?_⟩
  rintro ⟨K, hK⟩
  set F := phi^[K] L0 with hFdef
  have hF : phi F = F := by
    rw [hFdef, ← Function.iterate_succ_apply' phi K L0]
    exact hK (K + 1) (Nat.le_succ K)
  have hsub : L0 ⊆ F := L0_sub_iter K
  have h0 : H 0 ∈ F := hsub (by simp [L0])
  have h1 : H 1 ∈ F := hsub (by simp [L0])
  have h2 : H 2 ∈ F := hsub (by simp [L0])
  have hV : ∀ n : ℕ, V (n : ℝ) ∈ F ∧ V ((n : ℝ) + 1) ∈ F := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using hsub (by simp [L0]), by simpa using hsub (by simp [L0])⟩
    | succ n ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have := step hF h0 h1 h2 n ih.1 ih.2
      push_cast
      convert this using 2
      ring
  have hinf : F.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => V (n : ℝ)) ?_ (fun n => (hV n).1)
    intro n m h
    exact_mod_cast V_inj h
  exact hinf (iter_finite hfin hlines K).1
