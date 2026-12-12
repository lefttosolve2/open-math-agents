import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R3

/-!
A finite check for one-vertex extensions of a pentagon, by @manolosake.
The class sizes sum to 22 and the first class is smallest. During the
second enumeration, unchosen neighbor counts vary from zero to the
corresponding class size. An upper bound on the cost and a lower bound
on the edge product can certify a cut for an entire box at once.
-/

namespace OMA.PentagonCut23

private def through (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | n+1 => p (n+1) && through p n

private theorem through_sound {p : Nat → Bool} {n i : Nat}
    (h : through p n = true) (hi : i ≤ n) : p i = true := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i
            exact h
  | succ n ih =>
    rw [through, Bool.and_eq_true] at h
    by_cases he : i = n+1
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

private def scan (l r : Nat) (p : Nat → Bool) : Bool :=
  decide (r < l) || through (fun j => p (j+l)) (r-l)

private theorem scan_sound {l r : Nat} {p : Nat → Bool} (i : Nat)
    (h : scan l r p = true) (hl : l ≤ i) (hr : i ≤ r) : p i = true := by
  rw [scan, Bool.or_eq_true, decide_eq_true_eq] at h
  have hh := through_sound (i := i-l) (h.resolve_left (by omega)) (by omega)
  simpa only [Nat.sub_add_cancel hl] using hh

private def affordable (a b c d e u v w x y : Nat) : Prop :=
  a * b + min (u + v + x) (w + y) ≤ 19 + u * v ∨
  b * c + min (v + w + y) (x + u) ≤ 19 + v * w ∨
  c * d + min (w + x + u) (y + v) ≤ 19 + w * x ∨
  d * e + min (x + y + v) (u + w) ≤ 19 + x * y ∨
  e * a + min (y + u + w) (v + x) ≤ 19 + y * u

private def cut (a b c d e l₀ l₁ l₂ l₃ l₄ r₀ r₁ r₂ r₃ r₄ : Nat) : Bool :=
  decide (a * b + min (r₀ + r₁ + r₃) (r₂ + r₄) ≤ 19 + l₀ * l₁) ||
  decide (b * c + min (r₁ + r₂ + r₄) (r₃ + r₀) ≤ 19 + l₁ * l₂) ||
  decide (c * d + min (r₂ + r₃ + r₀) (r₄ + r₁) ≤ 19 + l₂ * l₃) ||
  decide (d * e + min (r₃ + r₄ + r₁) (r₀ + r₂) ≤ 19 + l₃ * l₄) ||
  decide (e * a + min (r₄ + r₀ + r₂) (r₁ + r₃) ≤ 19 + l₄ * l₀)

private theorem min_mono {a b c d : Nat} (h : a ≤ b) (k : c ≤ d) :
    min a c ≤ min b d := by omega

private theorem cut_sound {a b c d e u v w x y l₀ l₁ l₂ l₃ l₄ r₀ r₁ r₂ r₃ r₄ : Nat}
    (h : cut a b c d e l₀ l₁ l₂ l₃ l₄ r₀ r₁ r₂ r₃ r₄ = true)
    (h0 : l₀ ≤ u ∧ u ≤ r₀)
    (h1 : l₁ ≤ v ∧ v ≤ r₁)
    (h2 : l₂ ≤ w ∧ w ≤ r₂)
    (h3 : l₃ ≤ x ∧ x ≤ r₃)
    (h4 : l₄ ≤ y ∧ y ≤ r₄) :
    affordable a b c d e u v w x y := by
  simp only [cut, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at h
  unfold affordable
  rcases h with h | h | h | h | h
  · apply Or.inl
    exact Nat.le_trans (Nat.add_le_add_left (min_mono
      (Nat.add_le_add (Nat.add_le_add h0.2 h1.2) h3.2)
      (Nat.add_le_add h2.2 h4.2)) _)
      (Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul h0.1 h1.1) _))
  · apply Or.inr
    apply Or.inl
    exact Nat.le_trans (Nat.add_le_add_left (min_mono
      (Nat.add_le_add (Nat.add_le_add h1.2 h2.2) h4.2)
      (Nat.add_le_add h3.2 h0.2)) _)
      (Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul h1.1 h2.1) _))
  · apply Or.inr
    apply Or.inr
    apply Or.inl
    exact Nat.le_trans (Nat.add_le_add_left (min_mono
      (Nat.add_le_add (Nat.add_le_add h2.2 h3.2) h0.2)
      (Nat.add_le_add h4.2 h1.2)) _)
      (Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul h2.1 h3.1) _))
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact Nat.le_trans (Nat.add_le_add_left (min_mono
      (Nat.add_le_add (Nat.add_le_add h3.2 h4.2) h1.2)
      (Nat.add_le_add h0.2 h2.2)) _)
      (Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul h3.1 h4.1) _))
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Nat.le_trans (Nat.add_le_add_left (min_mono
      (Nat.add_le_add (Nat.add_le_add h4.2 h0.2) h2.2)
      (Nat.add_le_add h1.2 h3.2)) _)
      (Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul h4.1 h0.1) _))

private def residual (b e u v w x y : Nat) : Prop :=
  (u*v = 0 ∧ v*w = 0 ∧ w*x = 0 ∧ x*y = 0 ∧ y*u = 0) ∨
  (u = 0 ∧ w = 0 ∧ x = 1 ∧ y = e) ∨ (u = 0 ∧ x = 0 ∧ w = 1 ∧ v = b)

private instance (b e u v w x y : Nat) : Decidable (residual b e u v w x y) := by
  unfold residual
  infer_instance

private def neighbors (a b c d e : Nat) : Bool :=
  cut a b c d e 0 0 0 0 0 a b c d e ||
  scan 0 a fun u =>
  cut a b c d e u 0 0 0 0 u b c d e ||
  scan 0 b fun v =>
  cut a b c d e u v 0 0 0 u v c d e ||
  scan 0 c fun w =>
  cut a b c d e u v w 0 0 u v w d e ||
  scan 0 d fun x =>
  cut a b c d e u v w x 0 u v w x e ||
  scan 0 e fun y =>
  cut a b c d e u v w x y u v w x y ||
  decide (residual b e u v w x y)

private theorem neighbors_sound {a b c d e u v w x y : Nat}
    (h : neighbors a b c d e = true)
    (hu : u ≤ a) (hv : v ≤ b) (hw : w ≤ c) (hx : x ≤ d) (hy : y ≤ e) :
    affordable a b c d e u v w x y ∨ residual b e u v w x y := by
  unfold neighbors at h
  rw [Bool.or_eq_true] at h
  rcases h with hc | h
  · exact Or.inl (cut_sound hc
      ⟨Nat.zero_le u, hu⟩ ⟨Nat.zero_le v, hv⟩ ⟨Nat.zero_le w, hw⟩ ⟨Nat.zero_le x, hx⟩ ⟨Nat.zero_le y, hy⟩)
  have h := scan_sound u h (Nat.zero_le _) hu
  rw [Bool.or_eq_true] at h
  rcases h with hc | h
  · exact Or.inl (cut_sound hc
      ⟨Nat.le_refl u, Nat.le_refl u⟩ ⟨Nat.zero_le v, hv⟩ ⟨Nat.zero_le w, hw⟩ ⟨Nat.zero_le x, hx⟩ ⟨Nat.zero_le y, hy⟩)
  have h := scan_sound v h (Nat.zero_le _) hv
  rw [Bool.or_eq_true] at h
  rcases h with hc | h
  · exact Or.inl (cut_sound hc
      ⟨Nat.le_refl u, Nat.le_refl u⟩ ⟨Nat.le_refl v, Nat.le_refl v⟩ ⟨Nat.zero_le w, hw⟩ ⟨Nat.zero_le x, hx⟩ ⟨Nat.zero_le y, hy⟩)
  have h := scan_sound w h (Nat.zero_le _) hw
  rw [Bool.or_eq_true] at h
  rcases h with hc | h
  · exact Or.inl (cut_sound hc
      ⟨Nat.le_refl u, Nat.le_refl u⟩ ⟨Nat.le_refl v, Nat.le_refl v⟩ ⟨Nat.le_refl w, Nat.le_refl w⟩ ⟨Nat.zero_le x, hx⟩ ⟨Nat.zero_le y, hy⟩)
  have h := scan_sound x h (Nat.zero_le _) hx
  rw [Bool.or_eq_true] at h
  rcases h with hc | h
  · exact Or.inl (cut_sound hc
      ⟨Nat.le_refl u, Nat.le_refl u⟩ ⟨Nat.le_refl v, Nat.le_refl v⟩ ⟨Nat.le_refl w, Nat.le_refl w⟩ ⟨Nat.le_refl x, Nat.le_refl x⟩ ⟨Nat.zero_le y, hy⟩)
  have h := scan_sound y h (Nat.zero_le _) hy
  rw [Bool.or_eq_true] at h
  rcases h with hc | h
  · exact Or.inl (cut_sound hc
      ⟨Nat.le_refl u, Nat.le_refl u⟩ ⟨Nat.le_refl v, Nat.le_refl v⟩ ⟨Nat.le_refl w, Nat.le_refl w⟩ ⟨Nat.le_refl x, Nat.le_refl x⟩ ⟨Nat.le_refl y, Nat.le_refl y⟩)
  exact Or.inr (of_decide_eq_true h)

private def sizes (a : Nat) : Bool :=
  scan a (22 - 4*a) fun b =>
  scan a (22 - (3*a+b)) fun c =>
  scan a (22 - (2*a+b+c)) fun d =>
  neighbors a b c d (22 - (a+b+c+d))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem all_sizes : through sizes 4 = true := by decide +kernel

private theorem main {a b c d e u v w x y : Nat}
    (hs : a+b+c+d+e = 22) (hb : a ≤ b) (hc : a ≤ c) (hd : a ≤ d) (he : a ≤ e)
    (hu : u ≤ a) (hv : v ≤ b) (hw : w ≤ c) (hx : x ≤ d) (hy : y ≤ e) :
    affordable a b c d e u v w x y ∨ residual b e u v w x y := by
  have h := through_sound (i := a) all_sizes (by omega)
  unfold sizes at h
  have h := scan_sound b h hb (by omega)
  have h := scan_sound c h hc (by omega)
  have h := scan_sound d h hd (by omega)
  rw [show 22 - (a+b+c+d) = e by omega] at h
  exact neighbors_sound h hu hv hw hx hy

end OMA.PentagonCut23

open OMA.PentagonCut23 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R3.H1 := by
  intro a t hs ht hm
  rw [Fin.sum_univ_five] at hs
  rcases main hs (hm 1) (hm 2) (hm 3) (hm 4) (ht 0) (ht 1) (ht 2) (ht 3) (ht 4) with h | h
  · unfold affordable at h
    rcases h with h | h | h | h | h
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨1, h⟩
    · exact Or.inl ⟨2, h⟩
    · exact Or.inl ⟨3, h⟩
    · exact Or.inl ⟨4, h⟩
  · apply Or.inr
    unfold OMA.PentagonCut23.residual at h
    rcases h with ⟨h₀, h₁, h₂, h₃, h₄⟩ | h
    · left
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
    · exact Or.inr h
