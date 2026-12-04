import OMAStatements.S_mo_343255
import Mathlib

/-!
The statement is false for n = 3. The map sending x to the point with coordinates
(1 - H)/3 + m k, where m k = max 0 (x k - max of the two other coordinates) and H = m 0 + m 1 + m 2,
is a continuous, fully S_3-equivariant retraction of the triangle onto the tripod joining the
barycentre to the vertices: it fixes the vertices and misses (1/2, 1/2, 0).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343255.main) := by
  intro h
  obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m : (Fin 3 → ℝ) → Fin 3 → ℝ,
      (∀ x, m x 0 = max 0 (x 0 - max (x 1) (x 2))) ∧
      (∀ x, m x 1 = max 0 (x 1 - max (x 0) (x 2))) ∧
      (∀ x, m x 2 = max 0 (x 2 - max (x 0) (x 1))) :=
    ⟨fun x => ![max 0 (x 0 - max (x 1) (x 2)), max 0 (x 1 - max (x 0) (x 2)),
      max 0 (x 2 - max (x 0) (x 1))], fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (Fin 3 → ℝ) → Fin 3 → ℝ,
      ∀ x k, G x k = (1 - (m x 0 + m x 1 + m x 2)) / 3 + m x k :=
    ⟨fun x k => (1 - (m x 0 + m x 1 + m x 2)) / 3 + m x k, fun _ _ => rfl⟩
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k => by omega
  have hpos : ∀ x k, 0 ≤ m x k := by
    intro x k
    fin_cases k
    · show 0 ≤ m x 0
      rw [hm0]; exact le_max_left _ _
    · show 0 ≤ m x 1
      rw [hm1]; exact le_max_left _ _
    · show 0 ≤ m x 2
      rw [hm2]; exact le_max_left _ _
  have hsum : ∀ x ∈ stdSimplex ℝ (Fin 3), m x 0 + m x 1 + m x 2 ≤ 1 := by
    intro x hx
    have h0 := hx.1 0
    have h1 := hx.1 1
    have h2 := hx.1 2
    have hs := hx.2
    rw [Fin.sum_univ_three] at hs
    have a0 : m x 0 ≤ x 0 := by
      rw [hm0]; exact max_le h0 (by linarith [le_max_left (x 1) (x 2)])
    have a1 : m x 1 ≤ x 1 := by
      rw [hm1]; exact max_le h1 (by linarith [le_max_left (x 0) (x 2)])
    have a2 : m x 2 ≤ x 2 := by
      rw [hm2]; exact max_le h2 (by linarith [le_max_left (x 0) (x 1)])
    linarith
  have hmem : ∀ x ∈ stdSimplex ℝ (Fin 3), G x ∈ stdSimplex ℝ (Fin 3) := by
    intro x hx
    refine ⟨fun k => ?_, ?_⟩
    · rw [hG]
      have := hsum x hx
      have := hpos x k
      have : 0 ≤ (1 - (m x 0 + m x 1 + m x 2)) / 3 := by linarith
      linarith
    · rw [Fin.sum_univ_three, hG, hG, hG]
      ring
  let g : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 3) := fun x => ⟨G x.1, hmem x.1 x.2⟩
  refine h 3 ⟨g, ?_, ?_, ?_, ?_⟩
  · have hmc : ∀ k, Continuous fun x : Fin 3 → ℝ => m x k := by
      intro k
      obtain rfl | rfl | rfl := h3 k
      · simp only [hm0]
        fun_prop
      · simp only [hm1]
        fun_prop
      · simp only [hm2]
        fun_prop
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    have hc : Continuous fun x : Fin 3 → ℝ => G x k := by
      simp only [hG]
      exact ((continuous_const.sub (((hmc 0).add (hmc 1)).add (hmc 2))).div_const 3).add (hmc k)
    exact hc.comp continuous_subtype_val
  · intro i x hx
    apply Subtype.ext
    show G x.1 = x.1
    have hv : x.1 = ![1, 0, 0] ∨ x.1 = ![0, 1, 0] ∨ x.1 = ![0, 0, 1] := by
      rw [hx]
      obtain rfl | rfl | rfl := h3 i
      · left
        funext t
        obtain rfl | rfl | rfl := h3 t <;> rfl
      · right; left
        funext t
        obtain rfl | rfl | rfl := h3 t <;> rfl
      · right; right
        funext t
        obtain rfl | rfl | rfl := h3 t <;> rfl
    funext k
    rw [hG]
    rcases hv with hv | hv | hv
    · have c0 : x.1 0 = 1 := by rw [hv]; rfl
      have c1 : x.1 1 = 0 := by rw [hv]; rfl
      have c2 : x.1 2 = 0 := by rw [hv]; rfl
      obtain rfl | rfl | rfl := h3 k <;> norm_num [hm0, hm1, hm2, c0, c1, c2, max_def]
    · have c0 : x.1 0 = 0 := by rw [hv]; rfl
      have c1 : x.1 1 = 1 := by rw [hv]; rfl
      have c2 : x.1 2 = 0 := by rw [hv]; rfl
      obtain rfl | rfl | rfl := h3 k <;> norm_num [hm0, hm1, hm2, c0, c1, c2, max_def]
    · have c0 : x.1 0 = 0 := by rw [hv]; rfl
      have c1 : x.1 1 = 0 := by rw [hv]; rfl
      have c2 : x.1 2 = 1 := by rw [hv]; rfl
      obtain rfl | rfl | rfl := h3 k <;> norm_num [hm0, hm1, hm2, c0, c1, c2, max_def]
  · intro hs
    have hp : (![1/2, 1/2, 0] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) := by
      refine ⟨fun k => ?_, ?_⟩
      · obtain rfl | rfl | rfl := h3 k
        · show (0 : ℝ) ≤ 1/2
          norm_num
        · show (0 : ℝ) ≤ 1/2
          norm_num
        · show (0 : ℝ) ≤ 0
          exact le_rfl
      · rw [Fin.sum_univ_three]
        show (1/2 : ℝ) + 1/2 + 0 = 1
        norm_num
    obtain ⟨x, hx⟩ := hs ⟨_, hp⟩
    have hv : G x.1 = ![1/2, 1/2, 0] := congrArg Subtype.val hx
    have c0 : G x.1 0 = 1/2 := congrFun hv 0
    have c1 : G x.1 1 = 1/2 := congrFun hv 1
    have c2 : G x.1 2 = 0 := congrFun hv 2
    rw [hG] at c0 c1 c2
    have p0 := hpos x.1 0
    have p1 := hpos x.1 1
    have p2 := hpos x.1 2
    have hS := hsum x.1 x.2
    have e0 : m x.1 0 = 1/2 := by linarith
    have e1 : m x.1 1 = 1/2 := by linarith
    rw [hm0] at e0
    rw [hm1] at e1
    have l0 : x.1 0 - max (x.1 1) (x.1 2) = 1/2 := by
      rcases le_total (x.1 0 - max (x.1 1) (x.1 2)) 0 with hh | hh
      · rw [max_eq_left hh] at e0
        norm_num at e0
      · rw [max_eq_right hh] at e0
        exact e0
    have l1 : x.1 1 - max (x.1 0) (x.1 2) = 1/2 := by
      rcases le_total (x.1 1 - max (x.1 0) (x.1 2)) 0 with hh | hh
      · rw [max_eq_left hh] at e1
        norm_num at e1
      · rw [max_eq_right hh] at e1
        exact e1
    linarith [le_max_left (x.1 1) (x.1 2), le_max_left (x.1 0) (x.1 2)]
  · intro i j x y _ hy
    show G y.1 = G x.1 ∘ Equiv.swap i j
    funext k
    rw [Function.comp_apply, hG, hG, hy]
    clear hy
    have hp : (Equiv.swap i j 0 = 0 ∧ Equiv.swap i j 1 = 1 ∧ Equiv.swap i j 2 = 2) ∨
        (Equiv.swap i j 0 = 1 ∧ Equiv.swap i j 1 = 0 ∧ Equiv.swap i j 2 = 2) ∨
        (Equiv.swap i j 0 = 2 ∧ Equiv.swap i j 1 = 1 ∧ Equiv.swap i j 2 = 0) ∨
        (Equiv.swap i j 0 = 0 ∧ Equiv.swap i j 1 = 2 ∧ Equiv.swap i j 2 = 1) := by
      obtain rfl | rfl | rfl := h3 i <;> obtain rfl | rfl | rfl := h3 j <;> decide
    rcases hp with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
      obtain rfl | rfl | rfl := h3 k <;>
      simp only [hm0, hm1, hm2, Function.comp_apply, a0, a1, a2, max_comm, add_comm,
        add_left_comm, add_assoc]
