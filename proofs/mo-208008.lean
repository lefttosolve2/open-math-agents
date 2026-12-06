import OMAStatements.S_mo_208008

namespace OMA.W208008
open OMA.S_mo_208008 Filter Topology

noncomputable def sqd (a b : Plane) : ℝ := (a 0 - b 0)^2 + (a 1 - b 1)^2

lemma dist_eq_sqrt (a b : Plane) : dist a b = Real.sqrt (sqd a b) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]; rfl

lemma dist_le_iff (a b : Plane) {N : ℝ} (hN : 0 ≤ N) : dist a b ≤ N ↔ sqd a b ≤ N^2 := by
  rw [dist_eq_sqrt, Real.sqrt_le_left hN]

lemma dist_eq_of (a b : Plane) {N : ℝ} (hN : 0 ≤ N) (h : sqd a b = N^2) : dist a b = N := by
  rw [dist_eq_sqrt, h, Real.sqrt_sq hN]

lemma mk0 (x y : ℝ) : (!₂[x, y] : Plane) 0 = x := rfl
lemma mk1 (x y : ℝ) : (!₂[x, y] : Plane) 1 = y := rfl
lemma z0 : (0 : Plane) 0 = 0 := rfl
lemma z1 : (0 : Plane) 1 = 0 := rfl

lemma ext2 (a b : Plane) (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma sq0 {x y : ℝ} (h : x^2 + y^2 ≤ 0) : x = 0 ∧ y = 0 :=
  ⟨(pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg x)),
   (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith [sq_nonneg x]) (sq_nonneg y))⟩

lemma evpos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := eventually_mem_nhdsWithin

lemma ev_lt {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (h : f 0 < b) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε < b :=
  nhdsWithin_le_nhds ((hf.tendsto 0).eventually (gt_mem_nhds h))

lemma ev_gt {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (h : b < f 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), b < f ε :=
  nhdsWithin_le_nhds ((hf.tendsto 0).eventually (lt_mem_nhds h))

lemma tp (c a b : Plane) (r : ℝ) (hr : 0 ≤ r) (h1 : sqd a c = r^2) (h2 : sqd b c = r^2)
    (h3 : sqd a b = (2*r)^2) : IsTangentPair c r a b :=
  ⟨Metric.closedBall_subset_closedBall' (by rw [dist_eq_of _ _ hr h1]; linarith),
   Metric.closedBall_subset_closedBall' (by rw [dist_eq_of _ _ hr h2]; linarith),
   dist_eq_of _ _ (by linarith) h3⟩

lemma circ (N x y : ℝ) (hN : 0 < N) (h1 : N^2 ≤ x^2 + y^2) (h2 : x^2 + y^2 ≤ 9*N^2) :
    ∃ a b : ℝ, a^2 + b^2 = 4*N^2 ∧ (a - x)^2 + (b - y)^2 = N^2 := by
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = x^2 + y^2 := ⟨_, rfl⟩
  rw [← hd2] at h1 h2
  have hd : 0 < d2 := by linarith [pow_pos hN 2]
  obtain ⟨α, hα⟩ : ∃ α, α = (3*N^2 + d2)/(2*d2) := ⟨_, rfl⟩
  have e2 : 2*α*d2 = 3*N^2 + d2 := by
    rw [hα, show 2*((3*N^2+d2)/(2*d2))*d2 = (3*N^2+d2)/(2*d2)*(2*d2) by ring]
    exact div_mul_cancel₀ _ (mul_pos two_pos hd).ne'
  have e3 : (α*d2)^2 = ((3*N^2+d2)/2)^2 := by
    rw [show α*d2 = (3*N^2+d2)/2 by linarith]
  have hβ0 : 0 ≤ 4*N^2/d2 - α^2 := by
    rw [sub_nonneg, le_div_iff₀ hd]
    have hm := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
    have : α^2*d2*d2 ≤ 4*N^2*d2 := by nlinarith
    exact le_of_mul_le_mul_right this hd
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β^2 = 4*N^2/d2 - α^2 := ⟨_, Real.sq_sqrt hβ0⟩
  have hβ' : β^2*d2 = 4*N^2 - α^2*d2 := by
    rw [hβ, sub_mul, div_mul_cancel₀ _ hd.ne']
  refine ⟨α*x - β*y, α*y + β*x, ?_, ?_⟩
  · have : (α*x - β*y)^2 + (α*y + β*x)^2 = α^2*d2 + β^2*d2 := by rw [hd2]; ring
    linarith
  · have : (α*x - β*y - x)^2 + (α*y + β*x - y)^2 = α^2*d2 + β^2*d2 - 2*α*d2 + d2 := by
      rw [hd2]; ring
    linarith

lemma circ2 (N p0 p1 : ℝ) (_hN : 0 < N) (h1 : 0 < p0^2 + p1^2) (h2 : p0^2 + p1^2 < 16*N^2) :
    ∃ x y : ℝ, (p0 - x)^2 + (p1 - y)^2 = N^2 ∧ N^2 < x^2 + y^2 ∧ x^2 + y^2 < 9*N^2 := by
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = p0^2 + p1^2 := ⟨_, rfl⟩
  rw [← hr2] at h1 h2
  have hμ0 : 0 ≤ N^2/r2 - 1/16 := by
    rw [sub_nonneg, le_div_iff₀ h1]; linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ^2 = N^2/r2 - 1/16 := ⟨_, Real.sq_sqrt hμ0⟩
  have hμ' : μ^2*r2 = N^2 - r2/16 := by
    rw [hμ, sub_mul, div_mul_cancel₀ _ h1.ne']; ring
  have a1 : (p0 - (3/4*p0 - μ*p1))^2 + (p1 - (3/4*p1 + μ*p0))^2 = r2/16 + μ^2*r2 := by
    rw [hr2]; ring
  have a2 : (3/4*p0 - μ*p1)^2 + (3/4*p1 + μ*p0)^2 = 9*r2/16 + μ^2*r2 := by
    rw [hr2]; ring
  refine ⟨3/4*p0 - μ*p1, 3/4*p1 + μ*p0, ?_, ?_, ?_⟩ <;> linarith

lemma heven (S : Finset Plane) (N : ℝ) (hN : 0 < N)
    (H : ∀ (c₁ c₂ : Plane), IsTangentPair 0 (2 * N) c₁ c₂ →
        Odd (countInDisk S c₁ (2 * N)) ∧
        Odd (countInDisk S c₂ (2 * N)) ∧
        (∀ (c₁₁ c₁₂ : Plane), IsTangentPair c₁ N c₁₁ c₁₂ →
          Even (countInDisk S c₁₁ N) ∧ Even (countInDisk S c₁₂ N)) ∧
        (∀ (c₂₁ c₂₂ : Plane), IsTangentPair c₂ N c₂₁ c₂₂ →
          Even (countInDisk S c₂₁ N) ∧ Even (countInDisk S c₂₂ N)))
    (c : Plane) (h1 : N^2 ≤ c 0^2 + c 1^2) (h2 : c 0^2 + c 1^2 ≤ 9*N^2) :
    Even (countInDisk S c N) := by
  obtain ⟨a, b, hab, hac⟩ := circ N (c 0) (c 1) hN h1 h2
  have T1 : IsTangentPair 0 (2*N) !₂[a, b] !₂[-a, -b] :=
    tp _ _ _ _ (by linarith)
      (by simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, z0, z1]; linarith)
      (by simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, z0, z1]; linarith)
      (by simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
  have T2 : IsTangentPair !₂[a, b] N c !₂[2*a - c 0, 2*b - c 1] :=
    tp _ _ _ _ hN.le
      (by simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
      (by simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
      (by simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
  exact ((H _ _ T1).2.2.1 _ _ T2).1

lemma pert (S : Finset Plane) (N : ℝ) (c : Plane) (v0 v1 : ℝ) (hv : 0 < v0^2 + v1^2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ q ∈ S,
      ((q 0 - (c 0 + ε*v0))^2 + (q 1 - (c 1 + ε*v1))^2 ≤ N^2 ↔
        (sqd q c < N^2 ∨ (sqd q c = N^2 ∧ 0 < (q 0 - c 0)*v0 + (q 1 - c 1)*v1))) := by
  rw [Filter.eventually_all_finset]
  intro q _
  have hid : ∀ ε : ℝ, (q 0 - (c 0 + ε*v0))^2 + (q 1 - (c 1 + ε*v1))^2
      = sqd q c + ε*(ε*(v0^2+v1^2) - 2*((q 0 - c 0)*v0 + (q 1 - c 1)*v1)) := by
    intro ε; unfold sqd; ring
  rcases lt_trichotomy (sqd q c) (N^2) with h | h | h
  · have e := ev_lt (f := fun ε : ℝ => (q 0 - (c 0 + ε*v0))^2 + (q 1 - (c 1 + ε*v1))^2)
      (by fun_prop) (b := N^2) (by rw [hid]; linarith)
    filter_upwards [e] with ε hε
    exact ⟨fun _ => Or.inl h, fun _ => le_of_lt hε⟩
  · by_cases hI : 0 < (q 0 - c 0)*v0 + (q 1 - c 1)*v1
    · have e := ev_lt (f := fun ε : ℝ => ε*(v0^2+v1^2) - 2*((q 0 - c 0)*v0 + (q 1 - c 1)*v1))
        (by fun_prop) (b := 0) (by linarith)
      filter_upwards [e, evpos] with ε hε hε0
      refine ⟨fun _ => Or.inr ⟨h, hI⟩, fun _ => ?_⟩
      have hm := mul_pos hε0 (neg_pos.mpr hε)
      rw [hid]; linarith
    · filter_upwards [evpos] with ε hε0
      constructor
      · intro hle
        exfalso
        rw [hid] at hle
        have t1 : 0 < ε*(ε*(v0^2+v1^2)) := mul_pos hε0 (mul_pos hε0 hv)
        have t2 : 0 ≤ ε * -((q 0 - c 0)*v0 + (q 1 - c 1)*v1) :=
          mul_nonneg hε0.le (by linarith)
        linarith
      · rintro (h' | ⟨_, h'⟩)
        · linarith
        · exact absurd h' hI
  · have e := ev_gt (f := fun ε : ℝ => (q 0 - (c 0 + ε*v0))^2 + (q 1 - (c 1 + ε*v1))^2)
      (by fun_prop) (b := N^2) (by rw [hid]; linarith)
    filter_upwards [e] with ε hε
    constructor
    · intro hle; linarith
    · rintro (h' | ⟨h', _⟩) <;> linarith

noncomputable def G (S : Finset Plane) (c : Plane) (N v0 v1 : ℝ) : Finset Plane :=
  open Classical in
  S.filter (fun q => sqd q c < N^2 ∨ (sqd q c = N^2 ∧ 0 < (q 0 - c 0)*v0 + (q 1 - c 1)*v1))

lemma mem_G {S : Finset Plane} {c : Plane} {N v0 v1 : ℝ} {q : Plane} :
    q ∈ G S c N v0 v1 ↔
      q ∈ S ∧ (sqd q c < N^2 ∨ (sqd q c = N^2 ∧ 0 < (q 0 - c 0)*v0 + (q 1 - c 1)*v1)) := by
  unfold G; exact Finset.mem_filter

lemma evenG (S : Finset Plane) (N : ℝ) (hN : 0 < N)
    (Heven : ∀ c : Plane, N^2 ≤ c 0^2 + c 1^2 → c 0^2 + c 1^2 ≤ 9*N^2 →
      Even (countInDisk S c N))
    (c : Plane) (hc1 : N^2 < c 0^2 + c 1^2) (hc2 : c 0^2 + c 1^2 < 9*N^2)
    (v0 v1 : ℝ) (hv : 0 < v0^2 + v1^2) :
    Even (G S c N v0 v1).card := by
  classical
  have e1 := ev_gt (f := fun ε : ℝ => (c 0 + ε*v0)^2 + (c 1 + ε*v1)^2)
    (by fun_prop) (b := N^2) (by linarith)
  have e2 := ev_lt (f := fun ε : ℝ => (c 0 + ε*v0)^2 + (c 1 + ε*v1)^2)
    (by fun_prop) (b := 9*N^2) (by linarith)
  obtain ⟨ε, h1, h2, h3⟩ := (e1.and (e2.and (pert S N c v0 v1 hv))).exists
  have hE := Heven !₂[c 0 + ε*v0, c 1 + ε*v1] (le_of_lt h1) (le_of_lt h2)
  have key : G S c N v0 v1
      = S.filter (fun q => q ∈ Metric.closedBall (!₂[c 0 + ε*v0, c 1 + ε*v1] : Plane) N) := by
    ext q
    rw [mem_G, Finset.mem_filter]
    refine and_congr_right (fun hq => (h3 q hq).symm.trans ?_)
    rw [Metric.mem_closedBall, dist_le_iff _ _ hN.le]
    simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  unfold countInDisk at hE
  rw [key]
  convert hE

lemma lvl2 (S : Finset Plane) (N : ℝ) (hN : 0 < N) (c p : Plane)
    (hd : (p 0 - c 0)^2 + (p 1 - c 1)^2 = N^2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ S, sqd q c = N^2 →
      (0 < (q 0 - c 0)*(-(p 1 - c 1) + δ*(p 0 - c 0)) + (q 1 - c 1)*((p 0 - c 0) + δ*(p 1 - c 1)) ↔
        (0 < (q 0 - c 0)*(-(p 1 - c 1)) + (q 1 - c 1)*(p 0 - c 0) ∨ q = p)) := by
  have key : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ q ∈ S, (sqd q c = N^2 →
      (0 < (q 0 - c 0)*(-(p 1 - c 1) + δ*(p 0 - c 0)) + (q 1 - c 1)*((p 0 - c 0) + δ*(p 1 - c 1)) ↔
        (0 < (q 0 - c 0)*(-(p 1 - c 1)) + (q 1 - c 1)*(p 0 - c 0) ∨ q = p))) := by
    rw [Filter.eventually_all_finset]
    intro q _
    by_cases hD : sqd q c = N^2
    swap
    · exact Filter.Eventually.of_forall (fun δ h => absurd h hD)
    unfold sqd at hD
    rcases lt_trichotomy 0 ((q 0 - c 0)*(-(p 1 - c 1)) + (q 1 - c 1)*(p 0 - c 0)) with ha | ha | ha
    · have e := ev_gt (f := fun δ : ℝ => (q 0 - c 0)*(-(p 1 - c 1) + δ*(p 0 - c 0))
          + (q 1 - c 1)*((p 0 - c 0) + δ*(p 1 - c 1))) (by fun_prop) (b := 0) (by linarith)
      filter_upwards [e] with δ hδ
      exact fun _ => ⟨fun _ => Or.inl ha, fun _ => hδ⟩
    · filter_upwards [evpos] with δ hδ
      intro _
      obtain ⟨b, hb⟩ : ∃ b, b = (q 0 - c 0)*(p 0 - c 0) + (q 1 - c 1)*(p 1 - c 1) := ⟨_, rfl⟩
      have hexp : (q 0 - c 0)*(-(p 1 - c 1) + δ*(p 0 - c 0))
          + (q 1 - c 1)*((p 0 - c 0) + δ*(p 1 - c 1))
          = ((q 0 - c 0)*(-(p 1 - c 1)) + (q 1 - c 1)*(p 0 - c 0)) + δ*b := by
        rw [hb]; ring
      rw [hexp, ← ha, zero_add]
      constructor
      · intro h
        right
        have hbpos : 0 < b := by
          by_contra hb'
          have := mul_nonneg hδ.le (neg_nonneg.2 (not_lt.1 hb'))
          linarith
        have hsq : b^2 = ((q 0 - c 0)^2 + (q 1 - c 1)^2)*((p 0 - c 0)^2 + (p 1 - c 1)^2)
            - ((q 0 - c 0)*(-(p 1 - c 1)) + (q 1 - c 1)*(p 0 - c 0))^2 := by
          rw [hb]; ring
        rw [hD, hd, ← ha] at hsq
        have h3 : (b - N^2)*(b + N^2) = 0 := by linarith
        have hbN : b = N^2 := by
          rcases mul_eq_zero.1 h3 with h4 | h4
          · linarith
          · linarith [pow_pos hN 2]
        have h5 : (q 0 - p 0)^2 + (q 1 - p 1)^2 ≤ 0 := by
          have : (q 0 - p 0)^2 + (q 1 - p 1)^2
              = ((q 0 - c 0)^2 + (q 1 - c 1)^2) + ((p 0 - c 0)^2 + (p 1 - c 1)^2)
                - 2*((q 0 - c 0)*(p 0 - c 0) + (q 1 - c 1)*(p 1 - c 1)) := by ring
          rw [this, hD, hd, ← hb, hbN]; linarith
        obtain ⟨g0, g1⟩ := sq0 h5
        exact ext2 q p (by linarith) (by linarith)
      · rintro (h | h)
        · exact absurd h (lt_irrefl 0)
        · have hbN : b = N^2 := by rw [hb, h]; linarith
          rw [hbN]; exact mul_pos hδ (pow_pos hN 2)
    · have e := ev_lt (f := fun δ : ℝ => (q 0 - c 0)*(-(p 1 - c 1) + δ*(p 0 - c 0))
          + (q 1 - c 1)*((p 0 - c 0) + δ*(p 1 - c 1))) (by fun_prop) (b := 0) (by linarith)
      filter_upwards [e] with δ hδ
      intro _
      constructor
      · intro h; linarith
      · rintro (h | h)
        · linarith
        · rw [h] at ha; linarith
  obtain ⟨δ, h1, h2⟩ := (evpos.and key).exists
  exact ⟨δ, h1, h2⟩

lemma stepA (S : Finset Plane) (N : ℝ) (hN : 0 < N)
    (Heven : ∀ c : Plane, N^2 ≤ c 0^2 + c 1^2 → c 0^2 + c 1^2 ≤ 9*N^2 →
      Even (countInDisk S c N))
    (p : Plane) (hp : p ∈ S) (h1 : 0 < p 0^2 + p 1^2) (h2 : p 0^2 + p 1^2 < 16*N^2) :
    False := by
  obtain ⟨x, y, hd, hx1, hx2⟩ := circ2 N (p 0) (p 1) hN h1 h2
  obtain ⟨c, hd, hc1, hc2⟩ : ∃ c : Plane, (p 0 - c 0)^2 + (p 1 - c 1)^2 = N^2 ∧
      N^2 < c 0^2 + c 1^2 ∧ c 0^2 + c 1^2 < 9*N^2 := ⟨!₂[x, y], hd, hx1, hx2⟩
  obtain ⟨δ, hδ0, hδ⟩ := lvl2 S N hN c p hd
  have E1 := evenG S N hN Heven c hc1 hc2 (-(p 1 - c 1)) (p 0 - c 0)
    (by linarith [pow_pos hN 2])
  have E2 := evenG S N hN Heven c hc1 hc2 (-(p 1 - c 1) + δ*(p 0 - c 0))
    ((p 0 - c 0) + δ*(p 1 - c 1)) (by
      have : (-(p 1 - c 1) + δ*(p 0 - c 0))^2 + ((p 0 - c 0) + δ*(p 1 - c 1))^2
          = (1+δ^2)*((p 0 - c 0)^2 + (p 1 - c 1)^2) := by ring
      rw [this, hd]; positivity)
  have hset : G S c N (-(p 1 - c 1) + δ*(p 0 - c 0)) ((p 0 - c 0) + δ*(p 1 - c 1))
      = insert p (G S c N (-(p 1 - c 1)) (p 0 - c 0)) := by
    ext q
    rw [Finset.mem_insert, mem_G, mem_G]
    constructor
    · rintro ⟨hq, h | ⟨hD, hI⟩⟩
      · exact Or.inr ⟨hq, Or.inl h⟩
      · rcases (hδ q hq hD).1 hI with h | h
        · exact Or.inr ⟨hq, Or.inr ⟨hD, h⟩⟩
        · exact Or.inl h
    · rintro (h | ⟨hq, h | ⟨hD, hI⟩⟩)
      · rw [h]; exact ⟨hp, Or.inr ⟨hd, (hδ p hp hd).2 (Or.inr rfl)⟩⟩
      · exact ⟨hq, Or.inl h⟩
      · exact ⟨hq, Or.inr ⟨hD, (hδ q hq hD).2 (Or.inl hI)⟩⟩
  have hnot : p ∉ G S c N (-(p 1 - c 1)) (p 0 - c 0) := by
    rw [mem_G]
    rintro ⟨_, h | ⟨_, h⟩⟩
    · have : sqd p c = N^2 := hd
      linarith
    · linarith
  rw [hset, Finset.card_insert_of_notMem hnot] at E2
  exact Nat.even_add_one.1 E2 E1

end OMA.W208008

open OMA.S_mo_208008 OMA.W208008 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208008.main) := by
  rintro ⟨n, k, hn, S, -, hS, H⟩
  have hN : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  generalize (n:ℝ) = N at *
  have Heven := heven S N hN H
  have hN2 := pow_pos hN 2
  have hA : ∀ p ∈ S, p 0^2 + p 1^2 = 0 ∨ p 0^2 + p 1^2 = 16*N^2 := by
    intro p hp
    have h4 : p 0^2 + p 1^2 ≤ 16*N^2 := by
      have := hS p hp
      rw [Metric.mem_closedBall, dist_le_iff _ _ (by linarith)] at this
      simp only [sqd, z0, z1, sub_zero] at this
      linarith
    by_contra hcon
    rw [not_or] at hcon
    exact stepA S N hN Heven p hp (lt_of_le_of_ne (by positivity) (Ne.symm hcon.1))
      (lt_of_le_of_ne h4 hcon.2)
  have hA' : ∀ p ∈ S, p ≠ 0 → p 0^2 + p 1^2 = 16*N^2 := by
    intro p hp hne
    rcases hA p hp with h | h
    · obtain ⟨g0, g1⟩ := sq0 (le_of_eq h)
      exact absurd (ext2 p 0 g0 g1) hne
    · exact h
  classical
  by_cases h0 : (0:Plane) ∈ S
  · have E := Heven !₂[N, 0] (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
    have hc : countInDisk S !₂[N, 0] N = 1 := by
      unfold countInDisk
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext q
      rw [Finset.mem_filter, Finset.mem_singleton, Metric.mem_closedBall, dist_le_iff _ _ hN.le]
      simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor
      · rintro ⟨hq, hle⟩
        by_contra hne
        have h := hA' q hq hne
        nlinarith [sq_nonneg (q 0 - 4*N), sq_nonneg (q 1)]
      · intro h
        rw [h]
        exact ⟨h0, by simp only [z0, z1]; linarith⟩
    rw [hc] at E
    exact absurd E (by decide)
  · have T : IsTangentPair 0 (2*N) !₂[2*N, 0] !₂[-(2*N), 0] :=
      tp _ _ _ _ (by linarith)
        (by simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, z0, z1]; ring)
        (by simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, z0, z1]; ring)
        (by simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring)
    have O := (H _ _ T).1
    have hpos := O.pos
    unfold countInDisk at hpos
    obtain ⟨q, hq⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter, Metric.mem_closedBall, dist_le_iff _ _ (by linarith)] at hq
    obtain ⟨hqS, hle⟩ := hq
    simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    have hq16 := hA' q hqS (fun h => h0 (h ▸ hqS))
    obtain ⟨g0, g1⟩ := sq0 (x := q 0 - 4*N) (y := q 1) (by nlinarith)
    have E := Heven !₂[3*N, 0] (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
    have hc : countInDisk S !₂[3*N, 0] N = 1 := by
      unfold countInDisk
      rw [Finset.card_eq_one]
      refine ⟨q, ?_⟩
      ext q'
      rw [Finset.mem_filter, Finset.mem_singleton, Metric.mem_closedBall, dist_le_iff _ _ hN.le]
      simp only [sqd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor
      · rintro ⟨hq', hle'⟩
        have h16 := hA' q' hq' (fun h => h0 (h ▸ hq'))
        obtain ⟨k0, k1⟩ := sq0 (x := q' 0 - 4*N) (y := q' 1) (by nlinarith)
        exact ext2 q' q (by linarith) (by linarith)
      · intro h
        rw [h]
        refine ⟨hqS, ?_⟩
        have e0 : q 0 = 4*N := by linarith
        rw [e0, g1]; nlinarith
    rw [hc] at E
    exact absurd E (by decide)
