import OMAReductions.R_arxiv_2412_16150_R1

-- Step arxiv-2412.16150.R1.H2: hypothesis H2 of reduction arxiv-2412.16150.R1
-- Credit: @thehalvo
-- H2 := ∀ (r s : ℕ), 2 ≤ r → 2 ≤ s → ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),     MappingToriQuasiIsometric φ ψ → MappingToriQuasiIsometric ψ φ

open OMA.S_arxiv_2412_16150

namespace TorusQI

variable {r : ℕ} {φ : MulAut (Fiber r)} {x y z : TorusVertex r}

/- The infimum of the empty set of natural numbers is zero. To use a shortest
path we first show that the set of available lengths is always inhabited. -/
def lengths (φ : MulAut (Fiber r)) (x y : TorusVertex r) : Set ℕ :=
  {k | ∃ v : ℕ → TorusVertex r, v 0 = x ∧ v k = y ∧
    ∀ i < k, TorusAdjacent φ (v i) (v (i + 1))}

lemma zero_length (φ : MulAut (Fiber r)) (x : TorusVertex r) : 0 ∈ lengths φ x x :=
  ⟨fun _ => x, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩

lemma one_length (h : TorusAdjacent φ x y) : 1 ∈ lengths φ x y := by
  refine ⟨fun i => if i = 0 then x else y, rfl, rfl, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact h

lemma adjacent_symm (h : TorusAdjacent φ x y) : TorusAdjacent φ y x := by
  rcases h with ⟨he, hv⟩ | ⟨he, s, b, hm⟩
  · exact Or.inl ⟨he.symm, hv.symm⟩
  · refine Or.inr ⟨he.symm, s, !b, ?_⟩
    rw [← he, hm]
    cases b <;> simp

lemma reverse {n : ℕ} (h : n ∈ lengths φ x y) : n ∈ lengths φ y x := by
  obtain ⟨v, h₀, hn, step⟩ := h
  refine ⟨fun i => v (n - i), hn, by simpa using h₀, ?_⟩
  intro i hi
  have hstep := step (n - (i + 1)) (by omega)
  rw [show n - (i + 1) + 1 = n - i by omega] at hstep
  exact adjacent_symm hstep

lemma join {m n : ℕ} (h : m ∈ lengths φ x y) (k : n ∈ lengths φ y z) :
    m + n ∈ lengths φ x z := by
  obtain ⟨u, hu, hm, su⟩ := h
  obtain ⟨v, hv, hn, sv⟩ := k
  let w := fun i => if i < m then u i else v (i - m)
  have left (i : ℕ) (hi : i ≤ m) : w i = u i := by
    rcases hi.eq_or_lt with rfl | lt
    · simp [w, hv, hm]
    · exact if_pos lt
  have right (i : ℕ) (hi : m ≤ i) : w i = v (i - m) := if_neg (not_lt.mpr hi)
  refine ⟨w, (left 0 (Nat.zero_le _)).trans hu, ?_, ?_⟩
  · rw [right _ (by omega), Nat.add_sub_cancel_left, hn]
  · intro i hi
    by_cases hi' : i < m
    · rw [left _ (by omega), left _ (by omega)]
      exact su i hi'
    · rw [right _ (by omega), right _ (by omega), show i + 1 - m = i - m + 1 by omega]
      exact sv (i - m) (by omega)

/- At height zero the twisting automorphism acts as the identity.
Allow any starting word so that the multiplication case is concatenation. -/
lemma horizontal (φ : MulAut (Fiber r)) (g : Fiber r) :
    ∀ a : Fiber r, (lengths φ (a, 0) (a * g, 0)).Nonempty := by
  induction g using FreeGroup.induction_on with
  | C1 =>
    intro a
    rw [mul_one]
    exact ⟨0, zero_length φ _⟩
  | of s =>
    intro a
    refine ⟨1, one_length (Or.inr ⟨rfl, s, true, ?_⟩)⟩
    simp
  | inv_of s _ =>
    intro a
    refine ⟨1, one_length (Or.inr ⟨rfl, s, false, ?_⟩)⟩
    simp
  | mul g h ig ih =>
    intro a
    obtain ⟨m, hm⟩ := ig a
    obtain ⟨n, hn⟩ := ih (a * g)
    rw [← mul_assoc]
    exact ⟨m + n, join hm hn⟩

lemma vertical (φ : MulAut (Fiber r)) (a : Fiber r) (j : ℤ) :
    (lengths φ (a, 0) (a, j)).Nonempty := by
  induction j using Int.induction_on with
  | zero => exact ⟨0, zero_length φ _⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, join hn (one_length (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
  | pred i ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, join hn (one_length (Or.inl ⟨rfl, Or.inr (sub_add_cancel _ _).symm⟩))⟩

lemma shortest (φ : MulAut (Fiber r)) (x y : TorusVertex r) :
    torusDist φ x y ∈ lengths φ x y := by
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  obtain ⟨m, hm⟩ := vertical φ a i
  obtain ⟨n, hn⟩ := horizontal φ (a⁻¹ * b) a
  rw [mul_inv_cancel_left] at hn
  obtain ⟨k, hk⟩ := vertical φ b j
  exact Nat.sInf_mem (s := lengths φ (a, i) (b, j))
    ⟨m + n + k, join (join (reverse hm) hn) hk⟩

lemma torus_dist_symm (φ : MulAut (Fiber r)) (x y : TorusVertex r) :
    torusDist φ x y = torusDist φ y x := by
  exact le_antisymm (Nat.sInf_le (reverse (shortest φ y x)))
    (Nat.sInf_le (reverse (shortest φ x y)))

lemma torus_dist_triangle (φ : MulAut (Fiber r)) (x y z : TorusVertex r) :
    torusDist φ x z ≤ torusDist φ x y + torusDist φ y z :=
  Nat.sInf_le (join (shortest φ x y) (shortest φ y z))

lemma perturb {w : TorusVertex r} {C : ℕ}
    (hx : torusDist φ x y ≤ C) (hz : torusDist φ z w ≤ C) :
    torusDist φ x z ≤ torusDist φ y w + (C + C) := by
  rw [torus_dist_symm] at hz
  have h₁ := torus_dist_triangle φ x y z
  have h₂ := torus_dist_triangle φ y w z
  omega

end TorusQI

open TorusQI

/- Select g so that f (g u) stays within C of u. Moving both endpoints
costs at most C + C before applying the original distortion estimate. -/
theorem OMA.solution : OMA.R_arxiv_2412_16150_R1.H2 := by
  intro r s _ _ φ ψ h
  obtain ⟨f, K, C, hK, hf, hsurj⟩ := h
  choose g hg using hsurj
  have hg' (u : TorusVertex s) : torusDist ψ (f (g u)) u ≤ C := by
    rw [torus_dist_symm]
    exact hg u
  refine ⟨g, K, K * (C + C) + C, hK, ?_, ?_⟩
  · intro u v
    obtain ⟨h₁, h₂⟩ := hf (g u) (g v)
    constructor
    · have := perturb (hg u) (hg v)
      have hK₁ := Nat.le_mul_of_pos_left (C + C) hK
      omega
    · have := Nat.mul_le_mul_left K (perturb (hg' u) (hg' v))
      rw [Nat.mul_add] at this
      omega
  · intro x
    refine ⟨f x, ?_⟩
    have h₁ := (hf x (g (f x))).1
    have h₂ := Nat.mul_le_mul_left K (hg (f x))
    rw [Nat.mul_add]
    omega
