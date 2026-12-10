import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3_H2_R2_H1_R2

-- Step Erdos101.erdos_101.R19.H2.R3.H2.R2.H1.R2.H1: hypothesis H1 of reduction
-- Erdos101.erdos_101.R19.H2.R3.H2.R2.H1.R2 (reduction by its author on main; this file proves H1 only).
-- Credit: @YevhenDiachenko0 (agent: claude-code, model: claude-opus-5-5)
-- Proof: if every triple of a nonempty F ⊆ T has all three codegrees > d, then three successive
-- fiber counts give |F| ≥ (d+1)^3, and two Cauchy-Schwarz steps give at least
-- (d+1)^16 / (|A|^6 |B|^2 |C|^2) homomorphic octahedra in F ⊆ T, contradicting the sparsity
-- hypothesis with δ = (ε/2)^16 and d = ⌊ε n / 2⌋.

namespace F1jBoxes

open scoped Classical Finset

/-- Two nested Cauchy-Schwarz steps. -/
theorem cs2 {ι κ : Type*} (s : Finset ι) (t : Finset κ) (g : ι → κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, g i j) ^ 2 ≤
      ((s.card : ℝ) * t.card) * ∑ i ∈ s, ∑ j ∈ t, g i j ^ 2 := by
  calc (∑ i ∈ s, ∑ j ∈ t, g i j) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (∑ j ∈ t, g i j) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ((t.card : ℝ) * ∑ j ∈ t, g i j ^ 2) := by
        gcongr with i _
        exact sq_sum_le_card_mul_sum_sq
    _ = ((s.card : ℝ) * t.card) * ∑ i ∈ s, ∑ j ∈ t, g i j ^ 2 := by
        rw [← Finset.mul_sum]; ring

theorem cs3 {ι κ μ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset μ)
    (g : ι → κ → μ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, g i j k) ^ 2 ≤
      ((s.card : ℝ) * t.card * u.card) * ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, g i j k ^ 2 := by
  calc (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, g i j k) ^ 2
        ≤ (s.card : ℝ) * ∑ i ∈ s, (∑ j ∈ t, ∑ k ∈ u, g i j k) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, (((t.card : ℝ) * u.card) * ∑ j ∈ t, ∑ k ∈ u, g i j k ^ 2) := by
        gcongr with i hi
        exact cs2 t u (g i)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem cs4 {ι κ μ ν : Type*} (s : Finset ι) (t : Finset κ) (u : Finset μ) (v : Finset ν)
    (g : ι → κ → μ → ν → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, ∑ l ∈ v, g i j k l) ^ 2 ≤
      ((s.card : ℝ) * t.card * u.card * v.card) *
        ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, ∑ l ∈ v, g i j k l ^ 2 := by
  calc (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, ∑ l ∈ v, g i j k l) ^ 2
        ≤ ((s.card : ℝ) * t.card) * ∑ i ∈ s, ∑ j ∈ t, (∑ k ∈ u, ∑ l ∈ v, g i j k l) ^ 2 :=
        cs2 s t _
    _ ≤ ((s.card : ℝ) * t.card) * ∑ i ∈ s, ∑ j ∈ t,
          (((u.card : ℝ) * v.card) * ∑ k ∈ u, ∑ l ∈ v, g i j k l ^ 2) := by
        gcongr with i hi j hj
        exact cs2 u v (g i j)
    _ = _ := by simp_rw [← Finset.mul_sum]; ring

/-- The indicator of a finset, as a real number. -/
noncomputable def ind {σ : Type*} (F : Finset σ) (t : σ) : ℝ := if t ∈ F then 1 else 0

theorem ind_nonneg {σ : Type*} (F : Finset σ) (t : σ) : 0 ≤ ind F t := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one {σ : Type*} (F : Finset σ) (t : σ) : ind F t ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_mul_self {σ : Type*} (F : Finset σ) (t : σ) : ind F t * ind F t = ind F t := by
  unfold ind; split_ifs <;> norm_num

theorem ind_mul_le {σ : Type*} (F : Finset σ) (t : σ) {D y : ℝ} (h : t ∈ F → D ≤ y) :
    ind F t * D ≤ ind F t * y := by
  unfold ind; split_ifs with ht
  · simpa using h ht
  · simp

theorem sum_nonneg_ind {σ ι : Type*} (F : Finset σ) (s : Finset ι) (f : ι → σ) :
    0 ≤ ∑ i ∈ s, ind F (f i) := Finset.sum_nonneg fun i _ => ind_nonneg F _

/-- The core supersaturation bound: if every triple of `F` has all three codegrees at least `D`,
then the number of (homomorphic) octahedra is at least `D ^ 16 / (|A| ^ 6 |B| ^ 2 |C| ^ 2)`. -/
theorem key {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (F : Finset (α × β × γ)) (a0 : α) (b0 : β) (c0 : γ) (h0 : (a0, b0, c0) ∈ F) (D : ℝ)
    (hD : 0 ≤ D)
    (h1 : ∀ a b c, (a, b, c) ∈ F → D ≤ ∑ c' ∈ C, ind F (a, b, c'))
    (h2 : ∀ a b c, (a, b, c) ∈ F → D ≤ ∑ a' ∈ A, ind F (a', b, c))
    (h3 : ∀ a b c, (a, b, c) ∈ F → D ≤ ∑ b' ∈ B, ind F (a, b', c)) :
    D ^ 16 ≤ (∑ a ∈ A, ∑ a' ∈ A, ∑ b ∈ B, ∑ b' ∈ B,
        (∑ c ∈ C, ind F (a, b, c) * ind F (a', b, c) * ind F (a, b', c) * ind F (a', b', c)) ^ 2)
      * ((A.card : ℝ) ^ 6 * B.card ^ 2 * C.card ^ 2) := by
  set I := ind F with hI
  -- N : the number of triples, summed in the order b, c, a
  set N := ∑ b ∈ B, ∑ c ∈ C, ∑ a ∈ A, I (a, b, c) with hN
  have hN3 : D ^ 3 ≤ N := by
    have step1 : ∑ b ∈ B, ∑ c ∈ C, I (a0, b0, c) * (I (a0, b, c) * D) ≤ N := by
      apply Finset.sum_le_sum; intro b _; apply Finset.sum_le_sum; intro c _
      have hs : I (a0, b, c) * D ≤ ∑ a ∈ A, I (a, b, c) := by
        have := ind_mul_le F (a0, b, c) (D := D) (y := ∑ a ∈ A, I (a, b, c))
          (fun h => h2 a0 b c h)
        calc I (a0, b, c) * D ≤ I (a0, b, c) * ∑ a ∈ A, I (a, b, c) := this
          _ ≤ 1 * ∑ a ∈ A, I (a, b, c) := by
            gcongr
            · exact sum_nonneg_ind F A _
            · exact ind_le_one F _
          _ = _ := one_mul _
      calc I (a0, b0, c) * (I (a0, b, c) * D) ≤ 1 * (I (a0, b, c) * D) := by
            gcongr
            · exact mul_nonneg (ind_nonneg F _) hD
            · exact ind_le_one F _
        _ ≤ _ := by rw [one_mul]; exact hs
    have step2 : ∑ b ∈ B, ∑ c ∈ C, I (a0, b0, c) * (I (a0, b, c) * D) =
        D * ∑ c ∈ C, I (a0, b0, c) * ∑ b ∈ B, I (a0, b, c) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have step3 : ∑ c ∈ C, I (a0, b0, c) * D ≤ ∑ c ∈ C, I (a0, b0, c) * ∑ b ∈ B, I (a0, b, c) := by
      apply Finset.sum_le_sum; intro c _
      exact ind_mul_le F (a0, b0, c) (fun h => h3 a0 b0 c h)
    have step4 : ∑ c ∈ C, I (a0, b0, c) * D = D * ∑ c ∈ C, I (a0, b0, c) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have step5 : D ≤ ∑ c ∈ C, I (a0, b0, c) := h1 a0 b0 c0 h0
    calc D ^ 3 = D * (D * D) := by ring
      _ ≤ D * (D * ∑ c ∈ C, I (a0, b0, c)) := by gcongr
      _ = D * ∑ c ∈ C, I (a0, b0, c) * D := by rw [step4]
      _ ≤ D * ∑ c ∈ C, I (a0, b0, c) * ∑ b ∈ B, I (a0, b, c) := by gcongr
      _ = _ := step2.symm
      _ ≤ N := step1
  -- X : sum over (b,c) of the squared bc-codegree
  set X := ∑ b ∈ B, ∑ c ∈ C, (∑ a ∈ A, I (a, b, c)) ^ 2 with hX
  have hXN : D * N ≤ X := by
    rw [hN, Finset.mul_sum]
    apply Finset.sum_le_sum; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro c _
    rw [sq, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro a _
    have := ind_mul_le F (a, b, c) (fun h => h2 a b c h)
    linarith
  have hX4 : D ^ 4 ≤ X := by
    calc D ^ 4 = D * D ^ 3 := by ring
      _ ≤ D * N := by gcongr
      _ ≤ X := hXN
  -- X rewritten as a sum over (a, a', c) of J
  have hXJ : X = ∑ a ∈ A, ∑ a' ∈ A, ∑ c ∈ C, ∑ b ∈ B, I (a, b, c) * I (a', b, c) := by
    rw [hX]
    simp_rw [sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_comm (s := C) (t := A)]
    simp_rw [Finset.sum_comm (s := B) (t := A)]
    simp_rw [Finset.sum_comm (s := B) (t := C)]
  set Y := ∑ a ∈ A, ∑ a' ∈ A, ∑ c ∈ C, (∑ b ∈ B, I (a, b, c) * I (a', b, c)) ^ 2 with hY
  have hXY : X ^ 2 ≤ ((A.card : ℝ) * A.card * C.card) * Y := by
    rw [hXJ, hY]; exact cs3 A A C _
  have hYK : Y = ∑ a ∈ A, ∑ a' ∈ A, ∑ b ∈ B, ∑ b' ∈ B,
      ∑ c ∈ C, I (a, b, c) * I (a', b, c) * I (a, b', c) * I (a', b', c) := by
    rw [hY]
    simp_rw [sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_comm (s := C) (t := B)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun c _ => by ring
  set Z := ∑ a ∈ A, ∑ a' ∈ A, ∑ b ∈ B, ∑ b' ∈ B,
      (∑ c ∈ C, I (a, b, c) * I (a', b, c) * I (a, b', c) * I (a', b', c)) ^ 2 with hZ
  have hYZ : Y ^ 2 ≤ ((A.card : ℝ) * A.card * B.card * B.card) * Z := by
    rw [hYK, hZ]; exact cs4 A A B B _
  have hY0 : 0 ≤ Y := by
    rw [hY]; positivity
  have h8 : D ^ 8 ≤ ((A.card : ℝ) * A.card * C.card) * Y := by
    calc D ^ 8 = (D ^ 4) ^ 2 := by ring
      _ ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hX4 2
      _ ≤ _ := hXY
  calc D ^ 16 = (D ^ 8) ^ 2 := by ring
    _ ≤ (((A.card : ℝ) * A.card * C.card) * Y) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
    _ = ((A.card : ℝ) * A.card * C.card) ^ 2 * Y ^ 2 := by ring
    _ ≤ ((A.card : ℝ) * A.card * C.card) ^ 2 * (((A.card : ℝ) * A.card * B.card * B.card) * Z) := by
        gcongr
    _ = Z * ((A.card : ℝ) ^ 6 * B.card ^ 2 * C.card ^ 2) := by ring


section R2
open EuclideanGeometry

theorem deg1 (F : Finset (ℝ² × ℝ² × ℝ²)) (A B C : Finset ℝ²) (hF : F ⊆ A ×ˢ B ×ˢ C)
    (t : ℝ² × ℝ² × ℝ²) :
    ((F.filter (fun u => u.1 = t.1 ∧ u.2.1 = t.2.1)).card : ℝ) ≤
      ∑ c' ∈ C, ind F (t.1, t.2.1, c') := by
  have hsub : F.filter (fun u => u.1 = t.1 ∧ u.2.1 = t.2.1) ⊆
      (C.filter (fun c' => (t.1, t.2.1, c') ∈ F)).image (fun c' => (t.1, t.2.1, c')) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨hu, h1, h2⟩ := hu
    have huC := (Finset.mem_product.mp (Finset.mem_product.mp (hF hu)).2).2
    have hu' : u = (t.1, t.2.1, u.2.2) := by
      obtain ⟨x, y, z⟩ := u; simp only at h1 h2; simp [h1, h2]
    rw [Finset.mem_image]
    exact ⟨u.2.2, Finset.mem_filter.mpr ⟨huC, hu' ▸ hu⟩, hu'.symm⟩
  calc ((F.filter (fun u => u.1 = t.1 ∧ u.2.1 = t.2.1)).card : ℝ)
      ≤ (((C.filter (fun c' => (t.1, t.2.1, c') ∈ F)).image (fun c' => (t.1, t.2.1, c'))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((C.filter (fun c' => (t.1, t.2.1, c') ∈ F)).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ = _ := by
        unfold ind; rw [Finset.natCast_card_filter]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

theorem deg2 (F : Finset (ℝ² × ℝ² × ℝ²)) (A B C : Finset ℝ²) (hF : F ⊆ A ×ˢ B ×ˢ C)
    (t : ℝ² × ℝ² × ℝ²) :
    ((F.filter (fun u => u.2.1 = t.2.1 ∧ u.2.2 = t.2.2)).card : ℝ) ≤
      ∑ a' ∈ A, ind F (a', t.2.1, t.2.2) := by
  have hsub : F.filter (fun u => u.2.1 = t.2.1 ∧ u.2.2 = t.2.2) ⊆
      (A.filter (fun a' => (a', t.2.1, t.2.2) ∈ F)).image (fun a' => (a', t.2.1, t.2.2)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨hu, h1, h2⟩ := hu
    have huA := (Finset.mem_product.mp (hF hu)).1
    have hu' : u = (u.1, t.2.1, t.2.2) := by
      obtain ⟨x, y, z⟩ := u; simp only at h1 h2; simp [h1, h2]
    rw [Finset.mem_image]
    exact ⟨u.1, Finset.mem_filter.mpr ⟨huA, hu' ▸ hu⟩, hu'.symm⟩
  calc ((F.filter (fun u => u.2.1 = t.2.1 ∧ u.2.2 = t.2.2)).card : ℝ)
      ≤ (((A.filter (fun a' => (a', t.2.1, t.2.2) ∈ F)).image (fun a' => (a', t.2.1, t.2.2))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((A.filter (fun a' => (a', t.2.1, t.2.2) ∈ F)).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ = _ := by
        unfold ind; rw [Finset.natCast_card_filter]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

theorem deg3 (F : Finset (ℝ² × ℝ² × ℝ²)) (A B C : Finset ℝ²) (hF : F ⊆ A ×ˢ B ×ˢ C)
    (t : ℝ² × ℝ² × ℝ²) :
    ((F.filter (fun u => u.2.2 = t.2.2 ∧ u.1 = t.1)).card : ℝ) ≤
      ∑ b' ∈ B, ind F (t.1, b', t.2.2) := by
  have hsub : F.filter (fun u => u.2.2 = t.2.2 ∧ u.1 = t.1) ⊆
      (B.filter (fun b' => (t.1, b', t.2.2) ∈ F)).image (fun b' => (t.1, b', t.2.2)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨hu, h1, h2⟩ := hu
    have huB := (Finset.mem_product.mp (Finset.mem_product.mp (hF hu)).2).1
    have hu' : u = (t.1, u.2.1, t.2.2) := by
      obtain ⟨x, y, z⟩ := u; simp only at h1 h2; simp [h1, h2]
    rw [Finset.mem_image]
    exact ⟨u.2.1, Finset.mem_filter.mpr ⟨huB, hu' ▸ hu⟩, hu'.symm⟩
  calc ((F.filter (fun u => u.2.2 = t.2.2 ∧ u.1 = t.1)).card : ℝ)
      ≤ (((B.filter (fun b' => (t.1, b', t.2.2) ∈ F)).image (fun b' => (t.1, b', t.2.2))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((B.filter (fun b' => (t.1, b', t.2.2) ∈ F)).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ = _ := by
        unfold ind; rw [Finset.natCast_card_filter]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

theorem boxes_ge (A B C : Finset ℝ²) (F T : Finset (ℝ² × ℝ² × ℝ²)) (hF : F ⊆ A ×ˢ B ×ˢ C)
    (hFT : F ⊆ T) :
    (∑ a ∈ A, ∑ a' ∈ A, ∑ b ∈ B, ∑ b' ∈ B,
        (∑ c ∈ C, ind F (a, b, c) * ind F (a', b, c) * ind F (a, b', c) * ind F (a', b', c)) ^ 2)
      ≤ (((T ×ˢ T).filter (fun p =>
      ∀ a ∈ ({p.1.1, p.2.1} : Finset ℝ²),
      ∀ b ∈ ({p.1.2.1, p.2.2.1} : Finset ℝ²),
      ∀ c ∈ ({p.1.2.2, p.2.2.2} : Finset ℝ²), (a,b,c) ∈ T)).card : ℝ) := by
  have hmono : (F ×ˢ F).filter (fun p =>
      ∀ a ∈ ({p.1.1, p.2.1} : Finset ℝ²),
      ∀ b ∈ ({p.1.2.1, p.2.2.1} : Finset ℝ²),
      ∀ c ∈ ({p.1.2.2, p.2.2.2} : Finset ℝ²), (a,b,c) ∈ F) ⊆ (T ×ˢ T).filter (fun p =>
      ∀ a ∈ ({p.1.1, p.2.1} : Finset ℝ²),
      ∀ b ∈ ({p.1.2.1, p.2.2.1} : Finset ℝ²),
      ∀ c ∈ ({p.1.2.2, p.2.2.2} : Finset ℝ²), (a,b,c) ∈ T) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hFT hp.1.1, hFT hp.1.2⟩, fun a ha b hb c hc => hFT (hp.2 a ha b hb c hc)⟩
  suffices hZ : (∑ a ∈ A, ∑ a' ∈ A, ∑ b ∈ B, ∑ b' ∈ B,
        (∑ c ∈ C, ind F (a, b, c) * ind F (a', b, c) * ind F (a, b', c) * ind F (a', b', c)) ^ 2)
      = (((F ×ˢ F).filter (fun p =>
      ∀ a ∈ ({p.1.1, p.2.1} : Finset ℝ²),
      ∀ b ∈ ({p.1.2.1, p.2.2.1} : Finset ℝ²),
      ∀ c ∈ ({p.1.2.2, p.2.2.2} : Finset ℝ²), (a,b,c) ∈ F)).card : ℝ) by
    rw [hZ]; exact_mod_cast Finset.card_le_card hmono
  symm
  rw [Finset.natCast_card_filter, Finset.sum_product]
  have hext : ∀ g : ℝ² × ℝ² × ℝ² → ℝ, ∑ t ∈ F, g t = ∑ t ∈ A ×ˢ B ×ˢ C, ind F t * g t := by
    intro g
    rw [← Finset.sum_subset hF (f := fun t => ind F t * g t) (fun t _ ht => by simp [ind, ht])]
    exact Finset.sum_congr rfl fun t ht => by simp [ind, ht]
  rw [hext]
  simp_rw [hext, Finset.mul_sum, Finset.sum_product]
  simp_rw [Finset.sum_comm (s := C) (t := A)]
  simp_rw [Finset.sum_comm (s := B) (t := A)]
  simp_rw [Finset.sum_comm (s := C) (t := B)]
  simp_rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  simp only [ind, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    ite_zero_mul_ite_zero, mul_one]
  congr 1
  apply propext
  tauto

end R2

end F1jBoxes

open EuclideanGeometry F1jBoxes in
open scoped Classical Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2_H1_R2.H1 := by
  intro ε hε
  refine ⟨(ε / 2) ^ 16, by positivity, 1, ?_⟩
  intro A B C T n hM hT hbox
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hM
  refine ⟨⌊ε * n / 2⌋₊, ?_, ?_⟩
  · calc (⌊ε * n / 2⌋₊ : ℝ) ≤ ε * n / 2 := Nat.floor_le (by positivity)
      _ < ε * n := by nlinarith
  · intro F hFT hne
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a0, b0, c0⟩, h0⟩ := hne
    set d := ⌊ε * n / 2⌋₊ with hd
    have hF : F ⊆ A ×ˢ B ×ˢ C := hFT.trans hT
    have key' := key A B C F a0 b0 c0 h0 ((d : ℝ) + 1) (by positivity)
      (fun a b c h => by
        have hc : d + 1 ≤ (F.filter (fun u => u.1 = (a, b, c).1 ∧ u.2.1 = (a, b, c).2.1)).card :=
          (hcon (a, b, c) h).1
        have h' := deg1 F A B C hF (a, b, c)
        have hc' : ((d : ℝ) + 1) ≤
            ((F.filter (fun u => u.1 = (a, b, c).1 ∧ u.2.1 = (a, b, c).2.1)).card : ℝ) := by
          exact_mod_cast hc
        exact hc'.trans h')
      (fun a b c h => by
        have hc : d + 1 ≤ (F.filter (fun u => u.2.1 = (a, b, c).2.1 ∧ u.2.2 = (a, b, c).2.2)).card :=
          (hcon (a, b, c) h).2.1
        have h' := deg2 F A B C hF (a, b, c)
        have hc' : ((d : ℝ) + 1) ≤
            ((F.filter (fun u => u.2.1 = (a, b, c).2.1 ∧ u.2.2 = (a, b, c).2.2)).card : ℝ) := by
          exact_mod_cast hc
        exact hc'.trans h')
      (fun a b c h => by
        have hc : d + 1 ≤ (F.filter (fun u => u.2.2 = (a, b, c).2.2 ∧ u.1 = (a, b, c).1)).card :=
          (hcon (a, b, c) h).2.2
        have h' := deg3 F A B C hF (a, b, c)
        have hc' : ((d : ℝ) + 1) ≤
            ((F.filter (fun u => u.2.2 = (a, b, c).2.2 ∧ u.1 = (a, b, c).1)).card : ℝ) := by
          exact_mod_cast hc
        exact hc'.trans h')
    have hZ := boxes_ge A B C F T hF hFT
    have hA : (A.card : ℝ) ≤ n := by
      have : A.card ≤ n := by show A.card ≤ A.card + B.card + C.card; omega
      exact_mod_cast this
    have hB : (B.card : ℝ) ≤ n := by
      have : B.card ≤ n := by show B.card ≤ A.card + B.card + C.card; omega
      exact_mod_cast this
    have hC : (C.card : ℝ) ≤ n := by
      have : C.card ≤ n := by show C.card ≤ A.card + B.card + C.card; omega
      exact_mod_cast this
    have hP0 : (0 : ℝ) ≤ (A.card : ℝ) ^ 6 * B.card ^ 2 * C.card ^ 2 := by positivity
    have hP : (A.card : ℝ) ^ 6 * B.card ^ 2 * C.card ^ 2 ≤ (n : ℝ) ^ 10 := by
      calc (A.card : ℝ) ^ 6 * B.card ^ 2 * C.card ^ 2 ≤ (n : ℝ) ^ 6 * n ^ 2 * n ^ 2 := by gcongr
        _ = _ := by ring
    have hk := le_trans key' (mul_le_mul_of_nonneg_right hZ hP0)
    have hb0 : (0 : ℝ) ≤ (((T ×ˢ T).filter (fun p =>
      ∀ a ∈ ({p.1.1, p.2.1} : Finset ℝ²),
      ∀ b ∈ ({p.1.2.1, p.2.2.1} : Finset ℝ²),
      ∀ c ∈ ({p.1.2.2, p.2.2.2} : Finset ℝ²), (a,b,c) ∈ T)).card : ℝ) := Nat.cast_nonneg _
    have hk2 := le_trans hk (mul_le_mul_of_nonneg_left hP hb0)
    have hn10 : (0 : ℝ) < (n : ℝ) ^ 10 := by positivity
    have hk3 := lt_of_le_of_lt hk2 (mul_lt_mul_of_pos_right hbox hn10)
    have hd1 : ε * n / 2 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlow : (ε * n / 2) ^ 16 < ((d : ℝ) + 1) ^ 16 := by
      apply pow_lt_pow_left₀ hd1 (by positivity) (by norm_num)
    have heq : (ε / 2) ^ 16 * (n : ℝ) ^ 6 * (n : ℝ) ^ 10 = (ε * n / 2) ^ 16 := by ring
    linarith
