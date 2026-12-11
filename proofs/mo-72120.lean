import OMAStatements.S_mo_72120

open OMA.S_mo_72120

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72120.main) := by
  intro hmain
  have h2z : (2 : K) = 0 := CharTwo.two_eq_zero
  have hsum_eq : ∀ x y : K, x + y = 0 → x = y := fun x y h => by
    linear_combination h - y * h2z
  have hsq_eq_one : ∀ x : K, x ^ 2 = 1 → x = 1 := fun x hx => by
    have h0 : (x + 1) ^ 2 = 0 := by linear_combination hx + (x + 1) * h2z
    have h1 : x + 1 = 0 := by
      rw [sq] at h0
      exact (mul_eq_zero.mp h0).elim id id
    exact hsum_eq x 1 h1
  have hsq_eq_zero : ∀ x : K, x ^ 2 = 0 → x = 0 := fun x hx => by
    rw [sq] at hx
    exact (mul_eq_zero.mp hx).elim id id
  have h1 : ∀ v w : K × K, quot v = quot w ↔ (w = v ∨ ∃ g ∈ nontrivial, g v = w) := by
    intro ⟨a, b⟩ ⟨c, d⟩
    constructor
    · intro hq
      simp only [quot, Prod.mk.injEq] at hq
      rcases hq with ⟨h_s2, h_s3⟩
      have hroot : (c + a) * (c + b) * (c + (a + b)) = 0 := by
        have hpoly : (c + a) * (c + b) * (c + (a + b)) =
            c ^ 3 + (a ^ 2 + a * b + b ^ 2) * c + a * b * (a + b) := by
          linear_combination (a * c ^ 2 + b * c ^ 2 + a * b * c) * h2z
        have hpoly2 : (c + c) * (c + d) * (c + (c + d)) =
            c ^ 3 + (c ^ 2 + c * d + d ^ 2) * c + c * d * (c + d) := by
          linear_combination (c * c ^ 2 + d * c ^ 2 + c * d * c) * h2z
        have hcc : c + c = 0 := by linear_combination c * h2z
        rw [hpoly, h_s2, h_s3, ← hpoly2, hcc, zero_mul, zero_mul]
      rcases mul_eq_zero.mp hroot with h12 | hc3
      · rcases mul_eq_zero.mp h12 with hc1 | hc2
        · have hc : c = a := hsum_eq c a hc1
          rw [hc] at h_s2 ⊢
          have hfact : (d + b) * (d + (a + b)) = 0 := by
            linear_combination -h_s2 + (b ^ 2 + b * d + a * b) * h2z
          rcases mul_eq_zero.mp hfact with hd1 | hd2
          · left; ext <;> simp [hsum_eq d b hd1]
          · right; refine ⟨fun v => (v.1, v.1 + v.2), by simp [nontrivial], ?_⟩
            ext <;> simp [hsum_eq d (a + b) hd2]
        · have hc : c = b := hsum_eq c b hc2
          rw [hc] at h_s2 ⊢
          have hfact : (d + a) * (d + (a + b)) = 0 := by
            linear_combination -h_s2 + (a ^ 2 + a * d + a * b) * h2z
          rcases mul_eq_zero.mp hfact with hd1 | hd2
          · right; refine ⟨fun v => (v.2, v.1), by simp [nontrivial], ?_⟩
            ext <;> simp [hsum_eq d a hd1]
          · right; refine ⟨fun v => (v.2, v.1 + v.2), by simp [nontrivial], ?_⟩
            ext <;> simp [hsum_eq d (a + b) hd2]
      · have hc : c = a + b := hsum_eq c (a + b) hc3
        rw [hc] at h_s2 ⊢
        have hfact : (d + a) * (d + b) = 0 := by
          linear_combination -h_s2
        rcases mul_eq_zero.mp hfact with hd1 | hd2
        · right; refine ⟨fun v => (v.1 + v.2, v.1), by simp [nontrivial], ?_⟩
          ext <;> simp [hsum_eq d a hd1]
        · right; refine ⟨fun v => (v.1 + v.2, v.2), by simp [nontrivial], ?_⟩
          ext <;> simp [hsum_eq d b hd2]
    · rintro (hEq | ⟨g, hg, hEq⟩)
      · rw [hEq]
      · rw [← hEq]
        simp only [nontrivial, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;>
          simp only [quot, Prod.mk.injEq]
        · exact ⟨by ring, by ring⟩
        · exact ⟨by linear_combination -(a ^ 2 + a * b) * h2z,
                 by linear_combination -(a ^ 2 * b + a ^ 3) * h2z⟩
        · exact ⟨by linear_combination -(b ^ 2 + a * b) * h2z,
                 by linear_combination -(a * b ^ 2 + b ^ 3) * h2z⟩
        · exact ⟨by linear_combination -(b ^ 2 + a * b) * h2z,
                 by linear_combination -(a * b ^ 2 + b ^ 3) * h2z⟩
        · exact ⟨by linear_combination -(a ^ 2 + a * b) * h2z,
                 by linear_combination -(a ^ 2 * b + a ^ 3) * h2z⟩
  have h2 : branchLocus = {P : K × K | P.2 = 0} := by
    ext ⟨x, y⟩
    simp only [branchLocus, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨g, hg, hfix⟩, hq⟩
      have hy : y = a * b * (a + b) := (congrArg Prod.snd hq).symm
      rw [hy]
      simp only [nontrivial, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;>
        simp only [Prod.mk.injEq] at hfix
      · have hab : a + b = 0 := by linear_combination hfix.1 + a * h2z
        rw [hab, mul_zero]
      · have ha : a = 0 := by linear_combination hfix.2
        rw [ha, zero_mul, zero_mul]
      · have hb : b = 0 := by linear_combination hfix.1
        rw [hb, mul_zero, zero_mul]
      · have ha : a = 0 := by linear_combination hfix.2
        rw [ha, zero_mul, zero_mul]
      · have hb : b = 0 := by linear_combination hfix.1
        rw [hb, mul_zero, zero_mul]
    · intro hy
      subst hy
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 2)
      refine ⟨(r, 0), ⟨fun v => (v.1 + v.2, v.2), by simp [nontrivial], by simp⟩, ?_⟩
      simp [quot, hr]
  have hP0 : ((0 : K), (0 : K)) ∈ branchLocus := by rw [h2]; rfl
  have hP1 : ((1 : K), (0 : K)) ∈ branchLocus := by rw [h2]; rfl
  have heq := hmain h1 h2 (0, 0) hP0 (1, 0) hP1
  have hfib0 : quot ⁻¹' {((0 : K), (0 : K))} = {((0 : K), (0 : K))} := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, quot, Prod.mk.injEq]
    constructor
    · rintro ⟨h_s2, h_s3⟩
      rcases mul_eq_zero.mp h_s3 with hab | hab
      · rcases mul_eq_zero.mp hab with rfl | rfl
        · simp at h_s2; exact ⟨rfl, h_s2⟩
        · simp at h_s2; exact ⟨h_s2, rfl⟩
      · have he : a = b := hsum_eq a b hab
        subst he
        have hsq : a ^ 2 = 0 := by linear_combination h_s2 - a ^ 2 * h2z
        have ha : a = 0 := hsq_eq_zero a hsq
        exact ⟨ha, ha⟩
    · rintro ⟨rfl, rfl⟩; simp
  have hfib1 : quot ⁻¹' {((1 : K), (0 : K))} = {((1 : K), (0 : K)), ((0 : K), (1 : K)), ((1 : K), (1 : K))} := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, quot, Prod.mk.injEq]
    constructor
    · rintro ⟨h_s2, h_s3⟩
      rcases mul_eq_zero.mp h_s3 with hab | hab
      · rcases mul_eq_zero.mp hab with rfl | rfl
        · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add] at h_s2
          exact Or.inr (Or.inl ⟨rfl, hsq_eq_one b h_s2⟩)
        · simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h_s2
          exact Or.inl ⟨hsq_eq_one a h_s2, rfl⟩
      · have he : a = b := hsum_eq a b hab
        subst he
        have hsq : a ^ 2 = 1 := by linear_combination h_s2 - a ^ 2 * h2z
        have ha : a = 1 := hsq_eq_one a hsq
        exact Or.inr (Or.inr ⟨ha, ha⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp
      · simp
      · refine ⟨?_, ?_⟩
        · linear_combination h2z
        · linear_combination h2z
  rw [hfib0, hfib1] at heq
  have hc0 : Set.ncard ({((0 : K), (0 : K))} : Set (K × K)) = 1 := Set.ncard_singleton _
  have hc1 : Set.ncard ({((1 : K), (0 : K)), ((0 : K), (1 : K)), ((1 : K), (1 : K))} : Set (K × K)) = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp
    · simp
  omega
