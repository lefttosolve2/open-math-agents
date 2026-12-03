import OMAStatements.S_mo_348458

namespace OMA.X_mo_348458

open Set Finset OMA.S_mo_348458 OMA.S_mo_348458.LexTriangle OMA.S_mo_348458.LexSharp

lemma weighted_bound (n : ℕ) (S : Set (Fin (n + 1) → ℝ)) (c : Fin (n + 1) → ℝ) (b K t : ℝ)
    (hb : 0 < b) (hbK : b ≤ K) (ht : 1 ≤ t)
    (hS : ∀ z ∈ S, ∀ i, 0 ≤ z i) (hc : ∀ i, b ≤ c i)
    (hmin : ∀ (π : Equiv.Perm (Fin (n + 1))) x, OrderedMin S π x →
      ∀ z ∈ S, ∑ i, x i ≤ t * ∑ i, z i)
    (σ : Equiv.Perm (Fin (n + 1))) (hK : K ≤ c (σ 0)) (hK' : ∀ i, i ≠ σ 0 → c i ≤ K)
    (x : Fin (n + 1) → ℝ) (hx : OrderedMin S σ x) (z : Fin (n + 1) → ℝ) (hz : z ∈ S) :
    b * (∑ i, c i * x i) ≤ (t * K) * ∑ i, c i * z i := by
  classical
  let k := σ 0
  have hfirst : x k ≤ z k := hx.2 0 z hz (fun j hj => False.elim (by change j.val < 0 at hj; omega))
  have hSum := hmin σ x hx z hz
  have hSplit (y : Fin (n + 1) → ℝ) (a : ℝ) :
      ∑ i, c i * y i = a * ∑ i, y i + ∑ i, (c i - a) * y i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have hXu : ∑ i, c i * x i ≤ K * ∑ i, x i + (c k - K) * x k := by
    rw [hSplit x K]
    apply add_le_add_right
    calc
      ∑ i, (c i - K) * x i ≤ ∑ i, (if i = k then (c k - K) * x k else 0) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i = k
        · subst i; simp
        · rw [if_neg hi]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hK' i hi)) (hS x hx.1 i)
      _ = (c k - K) * x k := by simp
  have hZl : b * ∑ i, z i + (c k - b) * z k ≤ ∑ i, c i * z i := by
    rw [hSplit z b]
    apply add_le_add_right
    calc
      (c k - b) * z k = ∑ i, (if i = k then (c k - b) * z k else 0) := by simp
      _ ≤ ∑ i, (c i - b) * z i := by
        apply sum_le_sum
        intro i _
        by_cases hi : i = k
        · subst i; simp
        · rw [if_neg hi]
          exact mul_nonneg (sub_nonneg.mpr (hc i)) (hS z hz i)
  have hK0 : 0 ≤ K := (hb.le.trans hbK)
  have hTK : b ≤ t * K := hbK.trans (by simpa using mul_le_mul_of_nonneg_right ht hK0)
  have hcoeff : b * (c k - K) ≤ (t * K) * (c k - b) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hbK _) hb.le).trans
      (mul_le_mul_of_nonneg_right hTK (sub_nonneg.mpr (hc k)))
  calc
    b * (∑ i, c i * x i) ≤ b * (K * ∑ i, x i + (c k - K) * x k) :=
      mul_le_mul_of_nonneg_left hXu hb.le
    _ ≤ b * (K * (t * ∑ i, z i) + (c k - K) * z k) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hSum hK0)
        (mul_le_mul_of_nonneg_left hfirst (sub_nonneg.mpr hK))) hb.le
    _ ≤ (t * K) * (b * ∑ i, z i + (c k - b) * z k) := by
      have hh := mul_le_mul_of_nonneg_right hcoeff (hS z hz k)
      linarith only [hh, show
        b * (K * (t * ∑ i, z i) + (c k - K) * z k) -
          (t * K) * (b * ∑ i, z i + (c k - b) * z k) =
        (b * (c k - K)) * z k - ((t * K) * (c k - b)) * z k by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left hZl (hb.le.trans hTK)

lemma triangle_decompose (t u : ℝ) (x : Point) (hx : x ∈ P t u) :
    ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ a + b + d = 1 ∧
      x 0 = a * t + d * u ∧ x 1 = b * t + d * u ∧ x 2 = d * (1 - 2 * u) := by
  let S : Set Point := {z | ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ a + b + d = 1 ∧
    z 0 = a * t + d * u ∧ z 1 = b * t + d * u ∧ z 2 = d * (1 - 2 * u)}
  have hv : {A t, B t, D u} ⊆ S := by
    intro y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by simp [A]⟩
    · exact ⟨0, 1, 0, by simp [B]⟩
    · exact ⟨0, 0, 1, by simp [D]⟩
  have hc : Convex ℝ S := by
    intro v hv w hw r s hr hs hrs
    obtain ⟨a, b, d, ha, hb, hd, hsum, he₀, he₁, he₂⟩ := hv
    obtain ⟨a', b', d', ha', hb', hd', hsum', he₀', he₁', he₂'⟩ := hw
    refine ⟨r * a + s * a', r * b + s * b', r * d + s * d',
      add_nonneg (mul_nonneg hr ha) (mul_nonneg hs ha'),
      add_nonneg (mul_nonneg hr hb) (mul_nonneg hs hb'),
      add_nonneg (mul_nonneg hr hd) (mul_nonneg hs hd'), ?_, ?_, ?_, ?_⟩
    · nlinarith [congrArg (r * ·) hsum, congrArg (s * ·) hsum']
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₀, he₀']
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₁, he₁']
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₂, he₂']
      ring
  exact convexHull_min hv hc hx

lemma coords_nonnegative {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    ∀ x ∈ P t u, ∀ i, 0 ≤ x i := by
  intro x hx i
  obtain ⟨a, b, d, ha, hb, hd, _, h₀, h₁, h₂⟩ := triangle_decompose t u x hx
  fin_cases i
  · change 0 ≤ x 0; rw [h₀]; exact add_nonneg (mul_nonneg ha ht) (mul_nonneg hd hu)
  · change 0 ≤ x 1; rw [h₁]; exact add_nonneg (mul_nonneg hb ht) (mul_nonneg hd hu)
  · change 0 ≤ x 2; rw [h₂]; exact mul_nonneg hd (by linarith)

lemma min_sum {t u : ℝ} (ht : 1 ≤ t) : ∀ x ∈ P t u, 1 ≤ ∑ i, x i := by
  intro x hx
  obtain ⟨a, b, d, ha, hb, _, hs, h₀, h₁, h₂⟩ := triangle_decompose t u x hx
  simp only [Fin.sum_univ_three, h₀, h₁, h₂]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg ha hb)]

lemma zero_first {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (x : Point) (hx : x ∈ P t u)
    (h : x 0 = 0) : x = B t := by
  obtain ⟨a, b, d, ha, _, hd, hs, h₀, h₁, h₂⟩ := triangle_decompose t u x hx
  have ha' : a * t = 0 := by nlinarith [mul_nonneg ha ht.le, mul_nonneg hd hu.le]
  have hd' : d * u = 0 := by nlinarith [mul_nonneg ha ht.le, mul_nonneg hd hu.le]
  have ea := (mul_eq_zero.mp ha').resolve_right ht.ne'
  have ed := (mul_eq_zero.mp hd').resolve_right hu.ne'
  have eb : b = 1 := by linarith
  funext i
  fin_cases i <;> simp [h₀, h₁, h₂, ea, eb, ed, B]

lemma zero_second {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (x : Point) (hx : x ∈ P t u)
    (h : x 1 = 0) : x = A t := by
  obtain ⟨a, b, d, _, hb, hd, hs, h₀, h₁, h₂⟩ := triangle_decompose t u x hx
  have hb' : b * t = 0 := by nlinarith [mul_nonneg hb ht.le, mul_nonneg hd hu.le]
  have hd' : d * u = 0 := by nlinarith [mul_nonneg hb ht.le, mul_nonneg hd hu.le]
  have eb := (mul_eq_zero.mp hb').resolve_right ht.ne'
  have ed := (mul_eq_zero.mp hd').resolve_right hu.ne'
  have ea : a = 1 := by linarith
  funext i
  fin_cases i <;> simp [h₀, h₁, h₂, ea, eb, ed, A]

lemma ordered_unique {n : ℕ} {S : Set (Fin n → ℝ)} {σ : Equiv.Perm (Fin n)} {x y : Fin n → ℝ}
    (hx : OrderedMin S σ x) (hy : OrderedMin S σ y) : x = y := by
  have he (i : Fin n) : x (σ i) = y (σ i) := by
    refine (wellFounded_lt : WellFounded (fun a b : Fin n => a < b)).induction (C := fun j => x (σ j) = y (σ j)) i ?_
    intro i ih
    exact le_antisymm (hx.2 i y hy.1 (fun j hj => (ih j hj).symm))
      (hy.2 i x hx.1 ih)
  funext i
  simpa only [Equiv.apply_symm_apply] using he (σ.symm i)

lemma lex_first {t u : ℝ} (σ : Equiv.Perm (Fin 3)) (v : Point) (hv : v ∈ P t u)
    (hnn : ∀ x ∈ P t u, ∀ i, 0 ≤ x i) (h₀ : v (σ 0) = 0)
    (huniq : ∀ x ∈ P t u, x (σ 0) = 0 → x = v) : LexMin (P t u) σ v := by
  refine ⟨hv, fun i x hx hprev => ?_⟩
  by_cases hi : i = 0
  · subst i; rw [h₀]; exact hnn x hx _
  · rw [huniq x hx ((hprev 0 (by omega)).trans h₀)]

lemma lex_second {t u : ℝ} (σ : Equiv.Perm (Fin 3)) (v : Point) (hv : v ∈ P t u)
    (hnn : ∀ x ∈ P t u, ∀ i, 0 ≤ x i) (h₀ : v (σ 0) = 0) (h₁ : v (σ 1) = 0)
    (huniq : ∀ x ∈ P t u, x (σ 1) = 0 → x = v) : LexMin (P t u) σ v := by
  refine ⟨hv, fun i x hx hprev => ?_⟩
  by_cases hi : i = 0
  · subst i; rw [h₀]; exact hnn x hx _
  by_cases hi' : i = 1
  · subst i; rw [h₁]; exact hnn x hx _
  rw [huniq x hx ((hprev 1 (by omega)).trans h₁)]

lemma ordered_vertex {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hu' : u < 1 / 2)
    (σ : Equiv.Perm (Fin 3)) :
    ∃ v, LexMin (P t u) σ v ∧ (v = A t ∨ v = B t) := by
  have hvA : A t ∈ P t u := subset_convexHull ℝ _ (by simp)
  have hvB : B t ∈ P t u := subset_convexHull ℝ _ (by simp)
  have hnn := coords_nonnegative ht.le hu.le hu'.le
  have hcases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hcases (σ 0) with h₀ | h₀ | h₀
  · refine ⟨B t, lex_first σ _ hvB hnn (by simp [h₀, B]) ?_, Or.inr rfl⟩
    intro x hx hz
    exact zero_first ht hu x hx (h₀ ▸ hz)
  · refine ⟨A t, lex_first σ _ hvA hnn (by simp [h₀, A]) ?_, Or.inl rfl⟩
    intro x hx hz
    exact zero_second ht hu x hx (h₀ ▸ hz)
  rcases hcases (σ 1) with h₁ | h₁ | h₁
  · refine ⟨B t, lex_second σ _ hvB hnn (by simp [h₀, B]) (by simp [h₁, B]) ?_, Or.inr rfl⟩
    intro x hx hz
    exact zero_first ht hu x hx (h₁ ▸ hz)
  · refine ⟨A t, lex_second σ _ hvA hnn (by simp [h₀, A]) (by simp [h₁, A]) ?_, Or.inl rfl⟩
    intro x hx hz
    exact zero_second ht hu x hx (h₁ ▸ hz)
  · have h := σ.injective (h₀.trans h₁.symm)
    exact False.elim ((by decide : (0 : Fin 3) ≠ 1) h)

lemma small_parameter {b K M t C : ℝ} (hbK : b ≤ K) (hKM : K ≤ M) (hC : 0 ≤ C)
    (hgap : C * b < t * K) :
    ∃ u : ℝ, 0 < u ∧ u < 1 / 2 ∧ C * (b + (M + K - 2 * b) * u) < t * K := by
  let d := t * K - C * b
  let a := C * (M + K - 2 * b)
  have hd : 0 < d := sub_pos.mpr hgap
  have ha : 0 ≤ a := mul_nonneg hC (by linarith)
  have hden : 0 < 2 * (a + 1) := by linarith
  let u := min (1 / 4) (d / (2 * (a + 1)))
  refine ⟨u, lt_min (by norm_num) (div_pos hd hden), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  have h₁ : a * u ≤ a * (d / (2 * (a + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) ha
  have h₂ : a * (d / (2 * (a + 1))) < d := by
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith [mul_nonneg ha hd.le]
  have h₃ := h₁.trans_lt h₂
  dsimp [a, d] at h₃
  nlinarith

end OMA.X_mo_348458

open OMA.X_mo_348458 OMA.S_mo_348458 OMA.S_mo_348458.LexTriangle OMA.S_mo_348458.LexSharp

theorem OMA.solution : type_of% @OMA.S_mo_348458.main := by
  refine ⟨weighted_bound, ?_⟩
  intro b K M t C hb hbK hKM ht hC hgap
  obtain ⟨u, hu, hu', hlt⟩ := small_parameter hbK hKM hC hgap
  have ht0 : 0 < t := by linarith
  have hcost : cost (weights b K M) (D u) = b + (M + K - 2 * b) * u := by
    simp [cost, weights, D, Fin.sum_univ_three]
    ring
  refine ⟨u, hu, hu', coords_nonnegative ht0.le hu.le hu'.le,
    subset_convexHull ℝ _ (by simp), ?_, min_sum ht, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three, D]
    ring
  · rw [hcost]
    have h : 0 ≤ (M + K - 2 * b) * u := mul_nonneg (by linarith) hu.le
    linarith
  · intro σ
    obtain ⟨v, hv, _⟩ := ordered_vertex ht0 hu hu' σ
    exact ⟨v, hv, fun w hw => ordered_unique hw hv⟩
  · intro σ x hx
    obtain ⟨v, hv, hv'⟩ := ordered_vertex ht0 hu hu' σ
    have he := ordered_unique hx hv
    rw [he, hcost]
    rcases hv' with rfl | rfl
    · simp [A, cost, weights, Fin.sum_univ_three]
      exact hlt.trans_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hKM) ht0.le])
    · simpa [B, cost, weights, Fin.sum_univ_three, mul_comm] using hlt
