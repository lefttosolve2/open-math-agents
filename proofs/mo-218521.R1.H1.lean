import OMAReductions.R_mo_218521_R1
import Mathlib

theorem mo218521H1 : ∀ (G : Type) [Group G] [Group.IsNilpotent G],
    (∀ x y z : G, x⁻¹ * y⁻¹ * x * y * z = z * (x⁻¹ * y⁻¹ * x * y)) →
    ∀ (p : ℕ) (hp : p.Prime) (a : Fin p → G),
      (∀ x : G, (List.ofFn fun i => (a i)⁻¹ * x * a i).prod = 1) → ∀ x : G, x ^ (p ^ 2) = 1 := by
  intro G _ _ hc p _ a ha x
  -- products of central elements are central
  have hlist : ∀ L : List G, (∀ c ∈ L, ∀ w : G, c * w = w * c) →
      (∀ w : G, L.prod * w = w * L.prod) ∧ (L.map (fun c => x * c)).prod = x ^ L.length * L.prod := by
    intro L
    induction L with
    | nil => intro; simp
    | cons c L ih =>
      intro hL
      have hcw := hL c (by simp)
      obtain ⟨h1, h2⟩ := ih (fun d hd => hL d (by simp [hd]))
      refine ⟨fun w => ?_, ?_⟩
      · simp only [List.prod_cons]
        rw [mul_assoc, h1 w, ← mul_assoc, hcw w, mul_assoc]
      · simp only [List.map_cons, List.prod_cons, List.length_cons, h2, pow_succ']
        rw [mul_assoc, ← mul_assoc c, hcw (x ^ L.length), mul_assoc, mul_assoc]
  set L := List.ofFn fun i => x⁻¹ * (a i)⁻¹ * x * a i with hL
  have hLc : ∀ c ∈ L, ∀ w : G, c * w = w * c := by
    intro c hcL w
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcL
    exact hc x (a i) w
  obtain ⟨hPc, hprod⟩ := hlist L hLc
  have hconj : (List.ofFn fun i => (a i)⁻¹ * x * a i) = L.map (fun c => x * c) := by
    rw [hL, List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp]
    group
  have hlen : L.length = p := by rw [hL, List.length_ofFn]
  have hxp : x ^ p * L.prod = 1 := by
    rw [← hlen, ← hprod, ← hconj]; exact ha x
  have hxpc : ∀ w : G, x ^ p * w = w * x ^ p := by
    have : x ^ p = L.prod⁻¹ := eq_inv_of_mul_eq_one_left hxp
    intro w
    rw [this]
    have := hPc w⁻¹
    calc L.prod⁻¹ * w = (w⁻¹ * L.prod)⁻¹ := by group
      _ = (L.prod * w⁻¹)⁻¹ := by rw [this]
      _ = w * L.prod⁻¹ := by group
  have h2 := ha (x ^ p)
  have hterm : (fun i => (a i)⁻¹ * x ^ p * a i) = fun _ => x ^ p := by
    funext i
    rw [mul_assoc, hxpc (a i), ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hterm, List.ofFn_const, List.prod_replicate] at h2
  rw [pow_two, pow_mul]
  exact h2

theorem OMA.solution : OMA.R_mo_218521_R1.H1 := mo218521H1
